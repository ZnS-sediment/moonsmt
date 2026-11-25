#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
if [ -d "$ROOT/.moon-toolchain/bin" ]; then
  export MOON_HOME="$ROOT/.moon-toolchain"
  export PATH="$MOON_HOME/bin:$PATH"
fi
echo "Building MoonSMT JS ESM release bundle..."
moon build --target js --release
cp _build/js/release/build/src/wasm_bridge/wasm_bridge.js web/moonsmt_bundle.js
ls -lh web/moonsmt_bundle.js
echo "Done! Serve ./web with: python3 -m http.server 8080 -d web"
