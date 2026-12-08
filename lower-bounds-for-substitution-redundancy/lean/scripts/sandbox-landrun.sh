#!/bin/bash
# sandbox-landrun.sh -- macOS stand-in for `landrun`, for leanprover/comparator.
#
# Accepts the argument shape comparator (commit 3927ad3, Main.lean `buildLandrunArgs`) passes:
#   --best-effort --ro / --rw /dev -ldd -add-exec
#   [--env VAR]... [--ro PATH]... [--rwx PATH]... [--rox PATH]... -- CMD [ARGS...]
# and runs CMD under macOS `sandbox-exec -p <profile>` (Seatbelt; deprecated by Apple but present).
#
# What it DOES restrict (kernel-enforced by Seatbelt, inherited by all child processes):
#   * file writes: denied everywhere except under the --rw / --rwx paths (comparator passes
#     /dev and, for `lake build` only, <project>/.lake);
#   * network: all socket traffic denied (`deny network*`: inbound, outbound, bind; this
#     includes AF_UNIX sockets);
#   * environment: like real landrun, only the variables named by --env are passed on
#     (set SANDBOX_LANDRUN_KEEP_ENV=1 to pass the whole environment instead).
# What it does NOT restrict (differences from landrun/landlock):
#   * reads: everything readable by the user stays readable (comparator asks for `--ro /` anyway);
#   * execution: any executable may be run (landrun limits exec to --rox/--rwx paths;
#     here --rox is treated as read-only and adds no restriction);
#   * everything else is `(allow default)`: mach/XPC services, signals to other processes
#     of the user, sysctl, IPC, process-info are not restricted.
#   * It is not landlock; sandbox-exec is deprecated and its profile language is undocumented.
set -u

case "${1:-}" in
  -h|--help) sed -n '2,24p' "$0"; exit 0 ;;
  -V|--version) echo "sandbox-landrun.sh (macOS sandbox-exec wrapper; NOT landrun)" >&2; exit 0 ;;
esac

envs=()
writes=()
while [ $# -gt 0 ]; do
  case "$1" in
    --) shift; break ;;
    --env) envs+=("$2"); shift 2 ;;
    --rw|--rwx) writes+=("$2"); shift 2 ;;
    --ro|--rox) shift 2 ;;
    --bind-tcp|--connect-tcp|--log-level) shift 2 ;;
    --best-effort|-ldd|-add-exec|--ldd|--add-exec|--unrestricted-network|--unrestricted-filesystem)
      case "$1" in
        --unrestricted-*) echo "sandbox-landrun.sh: refusing unsupported flag $1" >&2; exit 2 ;;
      esac
      shift ;;
    -*) echo "sandbox-landrun.sh: unknown flag $1" >&2; exit 2 ;;
    *) break ;;
  esac
done
if [ $# -eq 0 ]; then echo "sandbox-landrun.sh: no command given" >&2; exit 2; fi

# Resolve the command before the environment is filtered (PATH may not be passed on).
cmd="$1"; shift
resolved=$(command -v -- "$cmd" 2>/dev/null) || { echo "sandbox-landrun.sh: command not found: $cmd" >&2; exit 127; }
case "$resolved" in /*) ;; *) resolved="$PWD/$resolved" ;; esac

sb_quote() {  # escape for an SBPL string literal
  printf '%s' "$1" | sed -e 's/\\/\\\\/g' -e 's/"/\\"/g'
}

profile='(version 1)
(allow default)
(deny network*)
(deny file-write* (subpath "/"))'
for p in ${writes[@]+"${writes[@]}"}; do
  # Seatbelt matches resolved paths (e.g. /tmp is /private/tmp), so canonicalise.
  if [ -e "$p" ]; then rp=$(/usr/bin/python3 -I -c 'import os,sys; print(os.path.realpath(sys.argv[1]))' "$p" 2>/dev/null) || rp="$p"; else rp="$p"; fi
  profile="$profile
(allow file-write* (subpath \"$(sb_quote "$rp")\"))"
  if [ "$rp" != "$p" ]; then
    profile="$profile
(allow file-write* (subpath \"$(sb_quote "$p")\"))"
  fi
done

echo "sandbox-landrun.sh: sandbox-exec (writes allowed only under: ${writes[*]-}; network denied): $cmd $*" >&2

if [ "${SANDBOX_LANDRUN_KEEP_ENV:-0}" = "1" ]; then
  exec /usr/bin/sandbox-exec -p "$profile" "$resolved" "$@"
fi
envargs=()
for v in ${envs[@]+"${envs[@]}"}; do
  if [ -n "${!v+x}" ]; then envargs+=("$v=${!v}"); fi
done
exec /usr/bin/sandbox-exec -p "$profile" /usr/bin/env -i ${envargs[@]+"${envargs[@]}"} "$resolved" "$@"
