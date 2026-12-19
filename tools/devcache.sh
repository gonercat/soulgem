#!/bin/bash
set -eu
[ $# -gt 0 ] || { echo "usage: devcache.sh lake build TARGET..." >&2; exit 2; }
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true LAKE_CACHE_DIR=${LAKE_CACHE_DIR:-$HOME/work/lake-cache}
mkdir -p "$LAKE_CACHE_DIR"
exec "$@"
