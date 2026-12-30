// kappa(x) = "blake3:" + hex(BLAKE3(exact bytes of x)). No envelope around the content.
import { blake3Hex } from "./blake3.mjs";
export const kappa = (bytes) => "blake3:" + blake3Hex(bytes instanceof Uint8Array ? bytes : Buffer.from(bytes, "utf8"));
