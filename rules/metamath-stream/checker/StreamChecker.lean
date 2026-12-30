module
import UniversalKernel.MmKernel
import Std.Data.HashMap

open UniversalKernel.MmKernel

namespace MmHost

/-! ### Pure-Lean BLAKE3 (exact-byte κ = "blake3:" ++ hex(BLAKE3(bytes))) -/

namespace Blake3

structure CV where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  w4 : UInt32
  w5 : UInt32
  w6 : UInt32
  w7 : UInt32
  deriving Inhabited

def IV : CV := {
  w0 := 0x6A09E667, w1 := 0xBB67AE85, w2 := 0x3C6EF372, w3 := 0xA54FF53A,
  w4 := 0x510E527F, w5 := 0x9B05688C, w6 := 0x1F83D9AB, w7 := 0x5BE0CD19
}

@[inline] def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] def loadU32LE (bytes : ByteArray) (off : Nat) : UInt32 :=
  (bytes.get! off).toUInt32
    ||| ((bytes.get! (off + 1)).toUInt32 <<< 8)
    ||| ((bytes.get! (off + 2)).toUInt32 <<< 16)
    ||| ((bytes.get! (off + 3)).toUInt32 <<< 24)

@[inline] def loadU32LEPartial (bytes : ByteArray) (off endOff : Nat) : UInt32 :=
  let b0 : UInt32 := if off < endOff then (bytes.get! off).toUInt32 else 0
  let b1 : UInt32 := if off + 1 < endOff then (bytes.get! (off + 1)).toUInt32 else 0
  let b2 : UInt32 := if off + 2 < endOff then (bytes.get! (off + 2)).toUInt32 else 0
  let b3 : UInt32 := if off + 3 < endOff then (bytes.get! (off + 3)).toUInt32 else 0
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

def compressCV (cv : CV)
    (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : UInt32)
    (counter : UInt64) (blockLen flags : UInt32) : CV := Id.run do
  let mut s0 := cv.w0; let mut s1 := cv.w1; let mut s2 := cv.w2; let mut s3 := cv.w3
  let mut s4 := cv.w4; let mut s5 := cv.w5; let mut s6 := cv.w6; let mut s7 := cv.w7
  let mut s8  : UInt32 := 0x6A09E667
  let mut s9  : UInt32 := 0xBB67AE85
  let mut s10 : UInt32 := 0x3C6EF372
  let mut s11 : UInt32 := 0xA54FF53A
  let mut s12 : UInt32 := counter.toUInt32
  let mut s13 : UInt32 := (counter >>> 32).toUInt32
  let mut s14 : UInt32 := blockLen
  let mut s15 : UInt32 := flags
  -- Round 0
  s0  := s0  + s4 + m0;  s12 := rotr32 (s12 ^^^ s0)  16; s8  := s8  + s12; s4 := rotr32 (s4 ^^^ s8)  12
  s0  := s0  + s4 + m1;  s12 := rotr32 (s12 ^^^ s0)   8; s8  := s8  + s12; s4 := rotr32 (s4 ^^^ s8)   7
  s1  := s1  + s5 + m2;  s13 := rotr32 (s13 ^^^ s1)  16; s9  := s9  + s13; s5 := rotr32 (s5 ^^^ s9)  12
  s1  := s1  + s5 + m3;  s13 := rotr32 (s13 ^^^ s1)   8; s9  := s9  + s13; s5 := rotr32 (s5 ^^^ s9)   7
  s2  := s2  + s6 + m4;  s14 := rotr32 (s14 ^^^ s2)  16; s10 := s10 + s14; s6 := rotr32 (s6 ^^^ s10) 12
  s2  := s2  + s6 + m5;  s14 := rotr32 (s14 ^^^ s2)   8; s10 := s10 + s14; s6 := rotr32 (s6 ^^^ s10)  7
  s3  := s3  + s7 + m6;  s15 := rotr32 (s15 ^^^ s3)  16; s11 := s11 + s15; s7 := rotr32 (s7 ^^^ s11) 12
  s3  := s3  + s7 + m7;  s15 := rotr32 (s15 ^^^ s3)   8; s11 := s11 + s15; s7 := rotr32 (s7 ^^^ s11)  7
  s0  := s0  + s5 + m8;  s15 := rotr32 (s15 ^^^ s0)  16; s10 := s10 + s15; s5 := rotr32 (s5 ^^^ s10) 12
  s0  := s0  + s5 + m9;  s15 := rotr32 (s15 ^^^ s0)   8; s10 := s10 + s15; s5 := rotr32 (s5 ^^^ s10)  7
  s1  := s1  + s6 + m10; s12 := rotr32 (s12 ^^^ s1)  16; s11 := s11 + s12; s6 := rotr32 (s6 ^^^ s11) 12
  s1  := s1  + s6 + m11; s12 := rotr32 (s12 ^^^ s1)   8; s11 := s11 + s12; s6 := rotr32 (s6 ^^^ s11)  7
  s2  := s2  + s7 + m12; s13 := rotr32 (s13 ^^^ s2)  16; s8  := s8  + s13; s7 := rotr32 (s7 ^^^ s8)  12
  s2  := s2  + s7 + m13; s13 := rotr32 (s13 ^^^ s2)   8; s8  := s8  + s13; s7 := rotr32 (s7 ^^^ s8)   7
  s3  := s3  + s4 + m14; s14 := rotr32 (s14 ^^^ s3)  16; s9  := s9  + s14; s4 := rotr32 (s4 ^^^ s9)  12
  s3  := s3  + s4 + m15; s14 := rotr32 (s14 ^^^ s3)   8; s9  := s9  + s14; s4 := rotr32 (s4 ^^^ s9)   7
  -- Round 1
  s0  := s0  + s4 + m2;  s12 := rotr32 (s12 ^^^ s0)  16; s8  := s8  + s12; s4 := rotr32 (s4 ^^^ s8)  12
  s0  := s0  + s4 + m6;  s12 := rotr32 (s12 ^^^ s0)   8; s8  := s8  + s12; s4 := rotr32 (s4 ^^^ s8)   7
  s1  := s1  + s5 + m3;  s13 := rotr32 (s13 ^^^ s1)  16; s9  := s9  + s13; s5 := rotr32 (s5 ^^^ s9)  12
  s1  := s1  + s5 + m10;  s13 := rotr32 (s13 ^^^ s1)   8; s9  := s9  + s13; s5 := rotr32 (s5 ^^^ s9)   7
  s2  := s2  + s6 + m7;  s14 := rotr32 (s14 ^^^ s2)  16; s10 := s10 + s14; s6 := rotr32 (s6 ^^^ s10) 12
  s2  := s2  + s6 + m0;  s14 := rotr32 (s14 ^^^ s2)   8; s10 := s10 + s14; s6 := rotr32 (s6 ^^^ s10)  7
  s3  := s3  + s7 + m4;  s15 := rotr32 (s15 ^^^ s3)  16; s11 := s11 + s15; s7 := rotr32 (s7 ^^^ s11) 12
  s3  := s3  + s7 + m13;  s15 := rotr32 (s15 ^^^ s3)   8; s11 := s11 + s15; s7 := rotr32 (s7 ^^^ s11)  7
  s0  := s0  + s5 + m1;  s15 := rotr32 (s15 ^^^ s0)  16; s10 := s10 + s15; s5 := rotr32 (s5 ^^^ s10) 12
  s0  := s0  + s5 + m11;  s15 := rotr32 (s15 ^^^ s0)   8; s10 := s10 + s15; s5 := rotr32 (s5 ^^^ s10)  7
  s1  := s1  + s6 + m12; s12 := rotr32 (s12 ^^^ s1)  16; s11 := s11 + s12; s6 := rotr32 (s6 ^^^ s11) 12
  s1  := s1  + s6 + m5; s12 := rotr32 (s12 ^^^ s1)   8; s11 := s11 + s12; s6 := rotr32 (s6 ^^^ s11)  7
  s2  := s2  + s7 + m9; s13 := rotr32 (s13 ^^^ s2)  16; s8  := s8  + s13; s7 := rotr32 (s7 ^^^ s8)  12
  s2  := s2  + s7 + m14; s13 := rotr32 (s13 ^^^ s2)   8; s8  := s8  + s13; s7 := rotr32 (s7 ^^^ s8)   7
  s3  := s3  + s4 + m15; s14 := rotr32 (s14 ^^^ s3)  16; s9  := s9  + s14; s4 := rotr32 (s4 ^^^ s9)  12
  s3  := s3  + s4 + m8; s14 := rotr32 (s14 ^^^ s3)   8; s9  := s9  + s14; s4 := rotr32 (s4 ^^^ s9)   7
  -- Round 2
  s0  := s0  + s4 + m3;  s12 := rotr32 (s12 ^^^ s0)  16; s8  := s8  + s12; s4 := rotr32 (s4 ^^^ s8)  12
  s0  := s0  + s4 + m4;  s12 := rotr32 (s12 ^^^ s0)   8; s8  := s8  + s12; s4 := rotr32 (s4 ^^^ s8)   7
  s1  := s1  + s5 + m10;  s13 := rotr32 (s13 ^^^ s1)  16; s9  := s9  + s13; s5 := rotr32 (s5 ^^^ s9)  12
  s1  := s1  + s5 + m12;  s13 := rotr32 (s13 ^^^ s1)   8; s9  := s9  + s13; s5 := rotr32 (s5 ^^^ s9)   7
  s2  := s2  + s6 + m13;  s14 := rotr32 (s14 ^^^ s2)  16; s10 := s10 + s14; s6 := rotr32 (s6 ^^^ s10) 12
  s2  := s2  + s6 + m2;  s14 := rotr32 (s14 ^^^ s2)   8; s10 := s10 + s14; s6 := rotr32 (s6 ^^^ s10)  7
  s3  := s3  + s7 + m7;  s15 := rotr32 (s15 ^^^ s3)  16; s11 := s11 + s15; s7 := rotr32 (s7 ^^^ s11) 12
  s3  := s3  + s7 + m14;  s15 := rotr32 (s15 ^^^ s3)   8; s11 := s11 + s15; s7 := rotr32 (s7 ^^^ s11)  7
  s0  := s0  + s5 + m6;  s15 := rotr32 (s15 ^^^ s0)  16; s10 := s10 + s15; s5 := rotr32 (s5 ^^^ s10) 12
  s0  := s0  + s5 + m5;  s15 := rotr32 (s15 ^^^ s0)   8; s10 := s10 + s15; s5 := rotr32 (s5 ^^^ s10)  7
  s1  := s1  + s6 + m9; s12 := rotr32 (s12 ^^^ s1)  16; s11 := s11 + s12; s6 := rotr32 (s6 ^^^ s11) 12
  s1  := s1  + s6 + m0; s12 := rotr32 (s12 ^^^ s1)   8; s11 := s11 + s12; s6 := rotr32 (s6 ^^^ s11)  7
  s2  := s2  + s7 + m11; s13 := rotr32 (s13 ^^^ s2)  16; s8  := s8  + s13; s7 := rotr32 (s7 ^^^ s8)  12
  s2  := s2  + s7 + m15; s13 := rotr32 (s13 ^^^ s2)   8; s8  := s8  + s13; s7 := rotr32 (s7 ^^^ s8)   7
  s3  := s3  + s4 + m8; s14 := rotr32 (s14 ^^^ s3)  16; s9  := s9  + s14; s4 := rotr32 (s4 ^^^ s9)  12
  s3  := s3  + s4 + m1; s14 := rotr32 (s14 ^^^ s3)   8; s9  := s9  + s14; s4 := rotr32 (s4 ^^^ s9)   7
  -- Round 3
  s0  := s0  + s4 + m10;  s12 := rotr32 (s12 ^^^ s0)  16; s8  := s8  + s12; s4 := rotr32 (s4 ^^^ s8)  12
  s0  := s0  + s4 + m7;  s12 := rotr32 (s12 ^^^ s0)   8; s8  := s8  + s12; s4 := rotr32 (s4 ^^^ s8)   7
  s1  := s1  + s5 + m12;  s13 := rotr32 (s13 ^^^ s1)  16; s9  := s9  + s13; s5 := rotr32 (s5 ^^^ s9)  12
  s1  := s1  + s5 + m9;  s13 := rotr32 (s13 ^^^ s1)   8; s9  := s9  + s13; s5 := rotr32 (s5 ^^^ s9)   7
  s2  := s2  + s6 + m14;  s14 := rotr32 (s14 ^^^ s2)  16; s10 := s10 + s14; s6 := rotr32 (s6 ^^^ s10) 12
  s2  := s2  + s6 + m3;  s14 := rotr32 (s14 ^^^ s2)   8; s10 := s10 + s14; s6 := rotr32 (s6 ^^^ s10)  7
  s3  := s3  + s7 + m13;  s15 := rotr32 (s15 ^^^ s3)  16; s11 := s11 + s15; s7 := rotr32 (s7 ^^^ s11) 12
  s3  := s3  + s7 + m15;  s15 := rotr32 (s15 ^^^ s3)   8; s11 := s11 + s15; s7 := rotr32 (s7 ^^^ s11)  7
  s0  := s0  + s5 + m4;  s15 := rotr32 (s15 ^^^ s0)  16; s10 := s10 + s15; s5 := rotr32 (s5 ^^^ s10) 12
  s0  := s0  + s5 + m0;  s15 := rotr32 (s15 ^^^ s0)   8; s10 := s10 + s15; s5 := rotr32 (s5 ^^^ s10)  7
  s1  := s1  + s6 + m11; s12 := rotr32 (s12 ^^^ s1)  16; s11 := s11 + s12; s6 := rotr32 (s6 ^^^ s11) 12
  s1  := s1  + s6 + m2; s12 := rotr32 (s12 ^^^ s1)   8; s11 := s11 + s12; s6 := rotr32 (s6 ^^^ s11)  7
  s2  := s2  + s7 + m5; s13 := rotr32 (s13 ^^^ s2)  16; s8  := s8  + s13; s7 := rotr32 (s7 ^^^ s8)  12
  s2  := s2  + s7 + m8; s13 := rotr32 (s13 ^^^ s2)   8; s8  := s8  + s13; s7 := rotr32 (s7 ^^^ s8)   7
  s3  := s3  + s4 + m1; s14 := rotr32 (s14 ^^^ s3)  16; s9  := s9  + s14; s4 := rotr32 (s4 ^^^ s9)  12
  s3  := s3  + s4 + m6; s14 := rotr32 (s14 ^^^ s3)   8; s9  := s9  + s14; s4 := rotr32 (s4 ^^^ s9)   7
  -- Round 4
  s0  := s0  + s4 + m12;  s12 := rotr32 (s12 ^^^ s0)  16; s8  := s8  + s12; s4 := rotr32 (s4 ^^^ s8)  12
  s0  := s0  + s4 + m13;  s12 := rotr32 (s12 ^^^ s0)   8; s8  := s8  + s12; s4 := rotr32 (s4 ^^^ s8)   7
  s1  := s1  + s5 + m9;  s13 := rotr32 (s13 ^^^ s1)  16; s9  := s9  + s13; s5 := rotr32 (s5 ^^^ s9)  12
  s1  := s1  + s5 + m11;  s13 := rotr32 (s13 ^^^ s1)   8; s9  := s9  + s13; s5 := rotr32 (s5 ^^^ s9)   7
  s2  := s2  + s6 + m15;  s14 := rotr32 (s14 ^^^ s2)  16; s10 := s10 + s14; s6 := rotr32 (s6 ^^^ s10) 12
  s2  := s2  + s6 + m10;  s14 := rotr32 (s14 ^^^ s2)   8; s10 := s10 + s14; s6 := rotr32 (s6 ^^^ s10)  7
  s3  := s3  + s7 + m14;  s15 := rotr32 (s15 ^^^ s3)  16; s11 := s11 + s15; s7 := rotr32 (s7 ^^^ s11) 12
  s3  := s3  + s7 + m8;  s15 := rotr32 (s15 ^^^ s3)   8; s11 := s11 + s15; s7 := rotr32 (s7 ^^^ s11)  7
  s0  := s0  + s5 + m7;  s15 := rotr32 (s15 ^^^ s0)  16; s10 := s10 + s15; s5 := rotr32 (s5 ^^^ s10) 12
  s0  := s0  + s5 + m2;  s15 := rotr32 (s15 ^^^ s0)   8; s10 := s10 + s15; s5 := rotr32 (s5 ^^^ s10)  7
  s1  := s1  + s6 + m5; s12 := rotr32 (s12 ^^^ s1)  16; s11 := s11 + s12; s6 := rotr32 (s6 ^^^ s11) 12
  s1  := s1  + s6 + m3; s12 := rotr32 (s12 ^^^ s1)   8; s11 := s11 + s12; s6 := rotr32 (s6 ^^^ s11)  7
  s2  := s2  + s7 + m0; s13 := rotr32 (s13 ^^^ s2)  16; s8  := s8  + s13; s7 := rotr32 (s7 ^^^ s8)  12
  s2  := s2  + s7 + m1; s13 := rotr32 (s13 ^^^ s2)   8; s8  := s8  + s13; s7 := rotr32 (s7 ^^^ s8)   7
  s3  := s3  + s4 + m6; s14 := rotr32 (s14 ^^^ s3)  16; s9  := s9  + s14; s4 := rotr32 (s4 ^^^ s9)  12
  s3  := s3  + s4 + m4; s14 := rotr32 (s14 ^^^ s3)   8; s9  := s9  + s14; s4 := rotr32 (s4 ^^^ s9)   7
  -- Round 5
  s0  := s0  + s4 + m9;  s12 := rotr32 (s12 ^^^ s0)  16; s8  := s8  + s12; s4 := rotr32 (s4 ^^^ s8)  12
  s0  := s0  + s4 + m14;  s12 := rotr32 (s12 ^^^ s0)   8; s8  := s8  + s12; s4 := rotr32 (s4 ^^^ s8)   7
  s1  := s1  + s5 + m11;  s13 := rotr32 (s13 ^^^ s1)  16; s9  := s9  + s13; s5 := rotr32 (s5 ^^^ s9)  12
  s1  := s1  + s5 + m5;  s13 := rotr32 (s13 ^^^ s1)   8; s9  := s9  + s13; s5 := rotr32 (s5 ^^^ s9)   7
  s2  := s2  + s6 + m8;  s14 := rotr32 (s14 ^^^ s2)  16; s10 := s10 + s14; s6 := rotr32 (s6 ^^^ s10) 12
  s2  := s2  + s6 + m12;  s14 := rotr32 (s14 ^^^ s2)   8; s10 := s10 + s14; s6 := rotr32 (s6 ^^^ s10)  7
  s3  := s3  + s7 + m15;  s15 := rotr32 (s15 ^^^ s3)  16; s11 := s11 + s15; s7 := rotr32 (s7 ^^^ s11) 12
  s3  := s3  + s7 + m1;  s15 := rotr32 (s15 ^^^ s3)   8; s11 := s11 + s15; s7 := rotr32 (s7 ^^^ s11)  7
  s0  := s0  + s5 + m13;  s15 := rotr32 (s15 ^^^ s0)  16; s10 := s10 + s15; s5 := rotr32 (s5 ^^^ s10) 12
  s0  := s0  + s5 + m3;  s15 := rotr32 (s15 ^^^ s0)   8; s10 := s10 + s15; s5 := rotr32 (s5 ^^^ s10)  7
  s1  := s1  + s6 + m0; s12 := rotr32 (s12 ^^^ s1)  16; s11 := s11 + s12; s6 := rotr32 (s6 ^^^ s11) 12
  s1  := s1  + s6 + m10; s12 := rotr32 (s12 ^^^ s1)   8; s11 := s11 + s12; s6 := rotr32 (s6 ^^^ s11)  7
  s2  := s2  + s7 + m2; s13 := rotr32 (s13 ^^^ s2)  16; s8  := s8  + s13; s7 := rotr32 (s7 ^^^ s8)  12
  s2  := s2  + s7 + m6; s13 := rotr32 (s13 ^^^ s2)   8; s8  := s8  + s13; s7 := rotr32 (s7 ^^^ s8)   7
  s3  := s3  + s4 + m4; s14 := rotr32 (s14 ^^^ s3)  16; s9  := s9  + s14; s4 := rotr32 (s4 ^^^ s9)  12
  s3  := s3  + s4 + m7; s14 := rotr32 (s14 ^^^ s3)   8; s9  := s9  + s14; s4 := rotr32 (s4 ^^^ s9)   7
  -- Round 6
  s0  := s0  + s4 + m11;  s12 := rotr32 (s12 ^^^ s0)  16; s8  := s8  + s12; s4 := rotr32 (s4 ^^^ s8)  12
  s0  := s0  + s4 + m15;  s12 := rotr32 (s12 ^^^ s0)   8; s8  := s8  + s12; s4 := rotr32 (s4 ^^^ s8)   7
  s1  := s1  + s5 + m5;  s13 := rotr32 (s13 ^^^ s1)  16; s9  := s9  + s13; s5 := rotr32 (s5 ^^^ s9)  12
  s1  := s1  + s5 + m0;  s13 := rotr32 (s13 ^^^ s1)   8; s9  := s9  + s13; s5 := rotr32 (s5 ^^^ s9)   7
  s2  := s2  + s6 + m1;  s14 := rotr32 (s14 ^^^ s2)  16; s10 := s10 + s14; s6 := rotr32 (s6 ^^^ s10) 12
  s2  := s2  + s6 + m9;  s14 := rotr32 (s14 ^^^ s2)   8; s10 := s10 + s14; s6 := rotr32 (s6 ^^^ s10)  7
  s3  := s3  + s7 + m8;  s15 := rotr32 (s15 ^^^ s3)  16; s11 := s11 + s15; s7 := rotr32 (s7 ^^^ s11) 12
  s3  := s3  + s7 + m6;  s15 := rotr32 (s15 ^^^ s3)   8; s11 := s11 + s15; s7 := rotr32 (s7 ^^^ s11)  7
  s0  := s0  + s5 + m14;  s15 := rotr32 (s15 ^^^ s0)  16; s10 := s10 + s15; s5 := rotr32 (s5 ^^^ s10) 12
  s0  := s0  + s5 + m10;  s15 := rotr32 (s15 ^^^ s0)   8; s10 := s10 + s15; s5 := rotr32 (s5 ^^^ s10)  7
  s1  := s1  + s6 + m2; s12 := rotr32 (s12 ^^^ s1)  16; s11 := s11 + s12; s6 := rotr32 (s6 ^^^ s11) 12
  s1  := s1  + s6 + m12; s12 := rotr32 (s12 ^^^ s1)   8; s11 := s11 + s12; s6 := rotr32 (s6 ^^^ s11)  7
  s2  := s2  + s7 + m3; s13 := rotr32 (s13 ^^^ s2)  16; s8  := s8  + s13; s7 := rotr32 (s7 ^^^ s8)  12
  s2  := s2  + s7 + m4; s13 := rotr32 (s13 ^^^ s2)   8; s8  := s8  + s13; s7 := rotr32 (s7 ^^^ s8)   7
  s3  := s3  + s4 + m7; s14 := rotr32 (s14 ^^^ s3)  16; s9  := s9  + s14; s4 := rotr32 (s4 ^^^ s9)  12
  s3  := s3  + s4 + m13; s14 := rotr32 (s14 ^^^ s3)   8; s9  := s9  + s14; s4 := rotr32 (s4 ^^^ s9)   7
  return {
    w0 := s0 ^^^ s8, w1 := s1 ^^^ s9, w2 := s2 ^^^ s10, w3 := s3 ^^^ s11,
    w4 := s4 ^^^ s12, w5 := s5 ^^^ s13, w6 := s6 ^^^ s14, w7 := s7 ^^^ s15
  }

@[inline] def parentCV (leftCv rightCv : CV) (flags : UInt32) : CV :=
  compressCV IV
    leftCv.w0 leftCv.w1 leftCv.w2 leftCv.w3 leftCv.w4 leftCv.w5 leftCv.w6 leftCv.w7
    rightCv.w0 rightCv.w1 rightCv.w2 rightCv.w3 rightCv.w4 rightCv.w5 rightCv.w6 rightCv.w7
    0 64 (4 ||| flags)

def chunkCV (bytes : ByteArray) (chunkOffset chunkLen : Nat) (chunkCounter : UInt64) (isRoot : Bool) : CV := Id.run do
  let mut cv := IV
  if chunkLen == 0 then
    let flags : UInt32 := 1 ||| 2 ||| (if isRoot then 8 else 0)
    return compressCV cv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 chunkCounter 0 flags
  let numBlocks := (chunkLen + 63) / 64
  for b in [:numBlocks] do
    let off := chunkOffset + b * 64
    let blen := Nat.min 64 (chunkLen - b * 64)
    let mut flags : UInt32 := 0
    if b == 0 then flags := flags ||| 1
    if b + 1 == numBlocks then
      flags := flags ||| 2
      if isRoot then flags := flags ||| 8
    if blen == 64 then
      cv := compressCV cv
        (loadU32LE bytes off)        (loadU32LE bytes (off + 4))
        (loadU32LE bytes (off + 8))  (loadU32LE bytes (off + 12))
        (loadU32LE bytes (off + 16)) (loadU32LE bytes (off + 20))
        (loadU32LE bytes (off + 24)) (loadU32LE bytes (off + 28))
        (loadU32LE bytes (off + 32)) (loadU32LE bytes (off + 36))
        (loadU32LE bytes (off + 40)) (loadU32LE bytes (off + 44))
        (loadU32LE bytes (off + 48)) (loadU32LE bytes (off + 52))
        (loadU32LE bytes (off + 56)) (loadU32LE bytes (off + 60))
        chunkCounter 64 flags
    else
      let endOff := off + blen
      cv := compressCV cv
        (loadU32LEPartial bytes off endOff)        (loadU32LEPartial bytes (off + 4) endOff)
        (loadU32LEPartial bytes (off + 8) endOff)  (loadU32LEPartial bytes (off + 12) endOff)
        (loadU32LEPartial bytes (off + 16) endOff) (loadU32LEPartial bytes (off + 20) endOff)
        (loadU32LEPartial bytes (off + 24) endOff) (loadU32LEPartial bytes (off + 28) endOff)
        (loadU32LEPartial bytes (off + 32) endOff) (loadU32LEPartial bytes (off + 36) endOff)
        (loadU32LEPartial bytes (off + 40) endOff) (loadU32LEPartial bytes (off + 44) endOff)
        (loadU32LEPartial bytes (off + 48) endOff) (loadU32LEPartial bytes (off + 52) endOff)
        (loadU32LEPartial bytes (off + 56) endOff) (loadU32LEPartial bytes (off + 60) endOff)
        chunkCounter blen.toUInt32 flags
  return cv

@[inline] def hexDigit (n : UInt8) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)

def pushWordHex (chars : Array Char) (x : UInt32) : Array Char := Id.run do
  let mut cs := chars
  for k in [:4] do
    let b : UInt8 := ((x >>> (k * 8).toUInt32) &&& 0xFF).toUInt8
    cs := cs.push (hexDigit (b >>> 4))
    cs := cs.push (hexDigit (b &&& 0x0F))
  return cs

def cvToHex (cv : CV) : String :=
  let cs := Array.mkEmpty 64
  let cs := pushWordHex cs cv.w0
  let cs := pushWordHex cs cv.w1
  let cs := pushWordHex cs cv.w2
  let cs := pushWordHex cs cv.w3
  let cs := pushWordHex cs cv.w4
  let cs := pushWordHex cs cv.w5
  let cs := pushWordHex cs cv.w6
  let cs := pushWordHex cs cv.w7
  String.ofList cs.toList

def hashBytes (bytes : ByteArray) : String := Id.run do
  let total := bytes.size
  if total ≤ 1024 then
    let cv := chunkCV bytes 0 total 0 true
    return "blake3:" ++ cvToHex cv
  let numChunks := (total + 1023) / 1024
  let mut stack : Array CV := Array.mkEmpty 64
  for c in [:numChunks] do
    let off := c * 1024
    let clen := Nat.min 1024 (total - off)
    let mut cv := chunkCV bytes off clen c.toUInt64 false
    if c + 1 < numChunks then
      let mut t := c + 1
      while t % 2 == 0 do
        let left := stack.back!
        stack := stack.pop
        cv := parentCV left cv 0
        t := t / 2
      stack := stack.push cv
    else
      while stack.size > 1 do
        let left := stack.back!
        stack := stack.pop
        cv := parentCV left cv 0
      let left := stack.back!
      let rootCv := parentCV left cv 8
      return "blake3:" ++ cvToHex rootCv
  return "blake3:"

end Blake3

/-- Read peak RSS (VmHWM) in KiB from /proc/self/status. -/
def readPeakRssKiB : IO Nat := do
  try
    let txt ← IO.FS.readFile "/proc/self/status"
    for line in txt.splitOn "\n" do
      if line.startsWith "VmHWM:" then
        let parts := (line.splitOn " ").filter (· ≠ "")
        if h : parts.length ≥ 2 then
          match parts[1].toNat? with
          | some n => return n
          | none => pure ()
    return 0
  catch _ =>
    return 0

/-- Split ASCII text into whitespace-separated tokens per Metamath §4.1.1
    (space 32, tab 9, LF 10, FF 12, CR 13). -/
def splitWhitespace (bytes : ByteArray) : Array String := Id.run do
  let n := bytes.size
  let mut out : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    while i < n && (bytes[i]! == 32 || bytes[i]! == 9 || bytes[i]! == 10 || bytes[i]! == 12 || bytes[i]! == 13) do
      i := i + 1
    let start := i
    while i < n && !(bytes[i]! == 32 || bytes[i]! == 9 || bytes[i]! == 10 || bytes[i]! == 12 || bytes[i]! == 13) do
      i := i + 1
    if start < i then
      match String.fromUTF8? (bytes.extract start i) with
      | some s => out := out.push s
      | none => out := out.push "<NON_UTF8>"
  return out

/-- Validate that all bytes are Metamath legal characters (whitespace 9,10,12,13,32 or printable ASCII 33..126). -/
def hasInvalidAsciiByte (bytes : ByteArray) : Option (Nat × UInt8) := Id.run do
  for i in [:bytes.size] do
    let b := bytes[i]!
    let ok := b == 9 || b == 10 || b == 12 || b == 13 || (b ≥ 32 && b ≤ 126)
    if !ok then
      return some (i, b)
  return none

/-- Does `t` contain the two-character sequence `a b`? -/
def hasSeq (t : String) (a b : Char) : Bool := Id.run do
  let cs := t.toList
  let mut prev : Option Char := none
  for c in cs do
    match prev with
    | some p => if p == a && c == b then return true
    | none => pure ()
    prev := some c
  return false

def isKeywordToken (t : String) : Bool :=
  t == "${" || t == "$}" || t == "$c" || t == "$v" || t == "$f" || t == "$e" ||
  t == "$d" || t == "$a" || t == "$p" || t == "$." || t == "$=" ||
  t == "$(" || t == "$)" || t == "$[" || t == "$]"

/-- Preprocessing state threaded through included files (Metamath book 4.1.2, 4.1.3):
    `depth` = number of open `${` blocks, `inStmt` = inside a statement that ends with `$.`. -/
structure PpState where
  depth : Nat := 0
  inStmt : Bool := false

/-- Resolve includes ($[ ... $]) and strip comments ($( ... $)) per Metamath 4.1.2.
    Enforces: comments may not contain the sequences `$(` or `$)`; keywords are whole
    whitespace-delimited tokens; a non-keyword token may not contain `$`; `$[` is allowed
    only in the outermost block and not inside a statement; an included file may not end
    inside a statement or comment; include file names may not contain `$`. -/
partial def loadTokensAux (path : System.FilePath) (included : Std.HashMap String Bool)
    (isIncluded : Bool) (pp : PpState) :
    IO (Except String (Array String × Std.HashMap String Bool × PpState)) := do
  let key := path.toString
  if included.contains key then
    return .ok (#[], included, pp)
  let included := included.insert key true
  let rawBytes ← try
    IO.FS.readBinFile path
  catch e =>
    return .error s!"cannot read {key}: {e}"
  match hasInvalidAsciiByte rawBytes with
  | some (pos, b) => return .error s!"invalid non-ASCII or control byte {b.toNat} at offset {pos} in {key}"
  | none => pure ()
  let toks := splitWhitespace rawBytes
  let mut out : Array String := #[]
  let mut incMap := included
  let mut i : Nat := 0
  let mut inComment := false
  let mut depth := pp.depth
  let mut inStmt := pp.inStmt
  while i < toks.size do
    let t := toks[i]!
    if inComment then
      if t == "$)" then
        inComment := false
      else if hasSeq t '$' '(' then
        return .error s!"nested comment: token {t} contains \"$(\" inside a comment in {key}"
      else if hasSeq t '$' ')' then
        return .error s!"token {t} contains \"$)\" inside a comment in {key}"
      i := i + 1
    else if t == "$(" then
      inComment := true
      i := i + 1
    else if t == "$)" then
      return .error "unmatched $)"
    else if t == "$[" then
      if depth != 0 then
        return .error s!"$[ inclusion is only allowed in the outermost block ({key})"
      if inStmt then
        return .error s!"$[ inclusion may not occur inside a statement ({key})"
      if i + 2 >= toks.size || toks[i + 2]! != "$]" then
        return .error "malformed $[ include"
      let incName := toks[i + 1]!
      if incName.toList.contains '$' then
        return .error s!"include file name {incName} may not contain $"
      let dir := path.parent.getD (System.FilePath.mk ".")
      match ← loadTokensAux (dir / incName) incMap true { depth := depth, inStmt := inStmt } with
      | .error e => return .error e
      | .ok (subToks, incMap2, pp2) =>
        out := out ++ subToks
        incMap := incMap2
        depth := pp2.depth
        inStmt := pp2.inStmt
      i := i + 3
    else
      if t == "$]" then
        return .error "A \"$[\" is required before \"$]\""
      if !isKeywordToken t && t.toList.contains '$' then
        return .error s!"token {t} contains \"$\" but is not a keyword in {key}"
      if t == "${" then
        depth := depth + 1
      else if t == "$}" then
        if depth > 0 then depth := depth - 1
      else if t == "$." then
        inStmt := false
      else if t == "$c" || t == "$v" || t == "$d" then
        inStmt := true
      else if !t.startsWith "$" then
        -- a label begins a statement; a math symbol is inside one
        inStmt := true
      out := out.push t
      i := i + 1
  if inComment then
    return .error "unclosed comment $("
  if isIncluded && inStmt then
    return .error s!"included file {key} ends inside a statement (incomplete statement)"
  return .ok (out, incMap, { depth := depth, inStmt := inStmt })

structure Interner where
  symToId : Std.HashMap String Nat := {}
  nextSym : Nat := 1
  lblToId : Std.HashMap String Nat := {}
  idToLbl : Std.HashMap Nat String := {}
  nextLbl : Nat := 1

def Interner.internSym (st : Interner) (s : String) : Nat × Interner :=
  match st.symToId[s]? with
  | some id => (id, st)
  | none =>
    let id := st.nextSym
    (id, { st with symToId := st.symToId.insert s id, nextSym := id + 1 })

def Interner.internLbl (st : Interner) (s : String) : Nat × Interner :=
  if s == "?" then (0, st)
  else match st.lblToId[s]? with
  | some id => (id, st)
  | none =>
    let id := st.nextLbl
    (id, { st with
      lblToId := st.lblToId.insert s id
      idToLbl := st.idToLbl.insert id s
      nextLbl := id + 1 })

def Interner.internSyms (st : Interner) (arr : Array String) : List Nat × Interner := Id.run do
  let mut cur := st
  let mut rev : List Nat := []
  for s in arr do
    let (id, cur2) := cur.internSym s
    cur := cur2
    rev := id :: rev
  return (rev.reverse, cur)

def Interner.internLbls (st : Interner) (arr : Array String) : List Nat × Interner := Id.run do
  let mut cur := st
  let mut rev : List Nat := []
  for s in arr do
    let (id, cur2) := cur.internLbl s
    cur := cur2
    rev := id :: rev
  return (rev.reverse, cur)

def stringsToCodeBytes (arr : Array String) : List Nat := Id.run do
  let mut rev : List Nat := []
  for s in arr do
    let bs := s.toUTF8
    for j in [:bs.size] do
      rev := bs[j]!.toNat :: rev
  return rev.reverse

/-- Bytes of a token as a `List Nat`, for the model's label / math symbol character rules. -/
def tokenByteList (t : String) : List Nat :=
  t.toUTF8.data.toList.map (fun b => b.toNat)

/-- Stream-parse tokens and feed each Stmt directly into UniversalKernel.MmKernel.stepStmt. -/
def runCheckDb (path : System.FilePath) (limit : Option Nat) (milestones : Bool) (emit : Bool := false) (emitFrom : Nat := 0) :
    IO (Except (Nat × Nat × String) (Nat × Nat × Array String)) := do
  let tStart ← IO.monoMsNow
  match ← loadTokensAux path {} false {} with
  | .error e => return .error (99, 0, e)
  | .ok (toks, _, _) =>
    let mut intern : Interner := {}
    let mut db : DbState := initDbState
    let mut i : Nat := 0
    let mut thmCount : Nat := 0
    let mut axCount : Nat := 0
    let mut thmLabels : Array String := #[]
    let mut hitLimit := false
    let mut declLabels : Std.HashMap String Bool := {}
    let mut declSyms : Std.HashMap String Bool := {}
    let mut varType : Std.HashMap String String := {}
    while i < toks.size && !hitLimit do
      let t := toks[i]!
      let mut stmtOpt : Option Stmt := none
      let mut isThmLbl : Option String := none
      if t == "${" then
        stmtOpt := some Stmt.beginScope
        i := i + 1
      else if t == "$}" then
        stmtOpt := some Stmt.endScope
        i := i + 1
      else if t == "$c" || t == "$v" || t == "$d" then
        let kw := t
        i := i + 1
        let mut syms : Array String := #[]
        while i < toks.size && toks[i]! != "$." do
          let tok := toks[i]!
          if tok.startsWith "$" then
            return .error (99, thmCount, s!"unexpected keyword {tok} inside {kw}")
          syms := syms.push tok
          i := i + 1
        if i ≥ toks.size then
          return .error (99, thmCount, s!"missing $. for {kw}")
        i := i + 1
        if syms.isEmpty then
          return .error (99, thmCount, s!"empty {kw} statement")
        if kw == "$c" || kw == "$v" then
          for sym in syms do
            if !isValidMathSymbolBytes (tokenByteList sym) then
              return .error (99, thmCount, s!"invalid math symbol {sym} in {kw}")
            declSyms := declSyms.insert sym true
            if declLabels.contains sym then
              return .error (99, thmCount, s!"label {sym} has the same name as a math symbol")
        let (ids, intern2) := intern.internSyms syms
        intern := intern2
        stmtOpt := some (if kw == "$c" then Stmt.constDecl ids else if kw == "$v" then Stmt.varDecl ids else Stmt.dvDecl ids)
      else
        if t.startsWith "$" then
          return .error (99, thmCount, s!"unexpected keyword {t}")
        if i + 1 ≥ toks.size then
          return .error (99, thmCount, s!"dangling label {t}")
        let lblStr := t
        let kw := toks[i + 1]!
        if lblStr == "?" then
          return .error (99, thmCount, "label cannot be ?")
        if !isValidLabelBytes (tokenByteList lblStr) then
          return .error (99, thmCount, s!"invalid label {lblStr}: only letters, digits, '_', '-', and '.' are allowed in labels")
        declLabels := declLabels.insert lblStr true
        if declSyms.contains lblStr then
          return .error (99, thmCount, s!"label {lblStr} has the same name as a math symbol")
        let (lblId, intern2) := intern.internLbl lblStr
        intern := intern2
        i := i + 2
        if kw == "$f" then
          if i + 2 ≥ toks.size || toks[i + 2]! != "$." then
            return .error (99, thmCount, s!"malformed $f {lblStr}")
          let tcStr := toks[i]!
          let vStr := toks[i + 1]!
          match varType[vStr]? with
          | some prevTc =>
            if prevTc != tcStr then
              return .error (99, thmCount, s!"variable {vStr} has type {prevTc} in an earlier $f but type {tcStr} in {lblStr}")
          | none => pure ()
          varType := varType.insert vStr tcStr
          let (tcId, in2) := intern.internSym tcStr
          let (vId, in3) := in2.internSym vStr
          intern := in3
          stmtOpt := some (Stmt.floatDecl lblId tcId vId)
          i := i + 3
        else if kw == "$e" || kw == "$a" then
          let mut syms : Array String := #[]
          while i < toks.size && toks[i]! != "$." do
            let tok := toks[i]!
            if tok.startsWith "$" then
              return .error (99, thmCount, s!"unexpected keyword {tok} inside {kw} {lblStr}")
            syms := syms.push tok
            i := i + 1
          if i ≥ toks.size then
            return .error (99, thmCount, s!"missing $. for {kw} {lblStr}")
          i := i + 1
          let (ids, in2) := intern.internSyms syms
          intern := in2
          if kw == "$a" then axCount := axCount + 1
          stmtOpt := some (if kw == "$e" then Stmt.essDecl lblId ids else Stmt.axiomDecl lblId ids)
        else if kw == "$p" then
          let mut syms : Array String := #[]
          while i < toks.size && toks[i]! != "$=" do
            let tok := toks[i]!
            if tok.startsWith "$" then
              return .error (99, thmCount, s!"unexpected keyword {tok} inside $p {lblStr} statement")
            syms := syms.push tok
            i := i + 1
          if i ≥ toks.size then
            return .error (99, thmCount, s!"missing $= for $p {lblStr}")
          i := i + 1
          let (exprIds, in2) := intern.internSyms syms
          intern := in2
          if i ≥ toks.size then
            return .error (99, thmCount, s!"missing proof for $p {lblStr}")
          let proofData ←
            if toks[i]! == "(" then
              i := i + 1
              let mut plbls : Array String := #[]
              while i < toks.size && toks[i]! != ")" do
                let tok := toks[i]!
                if tok.startsWith "$" then
                  return .error (99, thmCount, s!"unexpected keyword {tok} inside compressed labels of {lblStr}")
                plbls := plbls.push tok
                i := i + 1
              if i ≥ toks.size then
                return .error (99, thmCount, s!"missing ) in compressed proof of {lblStr}")
              i := i + 1
              let mut codeToks : Array String := #[]
              while i < toks.size && toks[i]! != "$." do
                let tok := toks[i]!
                if tok.startsWith "$" then
                  return .error (99, thmCount, s!"unexpected keyword {tok} inside compressed code of {lblStr}")
                codeToks := codeToks.push tok
                i := i + 1
              if i ≥ toks.size then
                return .error (99, thmCount, s!"missing $. in compressed proof of {lblStr}")
              i := i + 1
              let (plblIds, in3) := intern.internLbls plbls
              intern := in3
              pure (ProofData.compressed plblIds (stringsToCodeBytes codeToks))
            else
              let mut psteps : Array String := #[]
              while i < toks.size && toks[i]! != "$." do
                let tok := toks[i]!
                if tok.startsWith "$" then
                  return .error (99, thmCount, s!"unexpected keyword {tok} inside normal proof of {lblStr}")
                psteps := psteps.push tok
                i := i + 1
              if i ≥ toks.size then
                return .error (99, thmCount, s!"missing $. in normal proof of {lblStr}")
              i := i + 1
              let (pstepIds, in3) := intern.internLbls psteps
              intern := in3
              pure (ProofData.normal pstepIds)
          isThmLbl := some lblStr
          stmtOpt := some (Stmt.provableDecl lblId exprIds proofData)
        else
          return .error (99, thmCount, s!"unknown statement keyword {kw} after label {lblStr}")

      match stmtOpt with
      | none => pure ()
      | some st =>
        match stepStmt db st with
        | DbRes.err code cnt =>
          let lblInfo := isThmLbl.getD "<decl>"
          if emit then
            let now ← IO.monoMsNow
            IO.println s!"THM\t{thmCount + 1}\t{lblInfo}\tREFUSED\t{now - tStart}\t{code}"
            (← IO.getStdout).flush
          return .error (code, cnt, s!"kernel rejected at {lblInfo} with code {code}")
        | DbRes.ok db2 =>
          db := db2
          match isThmLbl with
          | some lblStr =>
            thmCount := thmCount + 1
            thmLabels := thmLabels.push lblStr
            if emit && thmCount > emitFrom then
              let now ← IO.monoMsNow
              IO.println s!"THM\t{thmCount}\t{lblStr}\tCHECKED_SO_FAR\t{now - tStart}"
              (← IO.getStdout).flush
            if milestones && (lblStr == "imor" || lblStr == "sp" || lblStr == "eqid" || lblStr == "addcom" || lblStr == "2p2e4" || thmCount % 10000 == 0) then
              let now ← IO.monoMsNow
              let rss ← readPeakRssKiB
              IO.println s!"MILESTONE\t{lblStr}\t{thmCount}\t{now - tStart}\t{rss}"
            match limit with
            | some lim => if thmCount ≥ lim then hitLimit := true
            | none => pure ()
          | none => pure ()

    for (l, _) in declLabels.toList do
      if declSyms.contains l then
        return .error (99, thmCount, s!"label {l} has the same name as a math symbol")

    if !hitLimit then
      match checkDatabaseAux [] db with
      | DbRes.err code cnt => return .error (code, cnt, s!"unclosed scope at EOF (code {code})")
      | DbRes.ok _ => pure ()
    return .ok (thmCount, axCount, thmLabels)

/-- Exact-byte kappa computed in-process by the compiled pure-Lean BLAKE3 implementation. -/
def computeFileKappa (path : System.FilePath) : IO String := do
  try
    let bs ← IO.FS.readBinFile path
    pure (Blake3.hashBytes bs)
  catch _ =>
    pure "blake3:unreadable"

/-- Incremental stdin mode. Reads the library bytes from stdin as they arrive, tokenizes and
    strips comments exactly as loadTokensAux does for a file without includes, and feeds each
    complete statement to stepStmt (generated from the LexLean model) as soon as it is complete.
    Prints the same THM / DONE / FAILED lines as --emit-theorems.
    A "$[" include outside a comment is refused here (INCLUDE_IN_STREAM), because the bytes of an
    included file are not part of the stream. -/
def isWsByte (b : UInt8) : Bool := b == 32 || b == 9 || b == 10 || b == 12 || b == 13

structure IncSt where
  intern : Interner := {}
  db : DbState := initDbState
  thmCount : Nat := 0
  axCount : Nat := 0
  declLabels : Std.HashMap String Bool := {}
  declSyms : Std.HashMap String Bool := {}
  varType : Std.HashMap String String := {}
  inComment : Bool := false
  depth : Nat := 0
  pending : Array String := #[]
  failed : Option (Nat × Nat × String) := none
  tStart : Nat := 0

/-- Preprocess one raw token (comment stripping and include rules), as loadTokensAux. -/
def IncSt.rawToken (st : IncSt) (t : String) : Except String (IncSt × Option String) :=
  if st.inComment then
    if t == "$)" then .ok ({ st with inComment := false }, none)
    else if hasSeq t '$' '(' then .error s!"nested comment: token {t} contains \"$(\" inside a comment in <stdin>"
    else if hasSeq t '$' ')' then .error s!"token {t} contains \"$)\" inside a comment in <stdin>"
    else .ok (st, none)
  else if t == "$(" then .ok ({ st with inComment := true }, none)
  else if t == "$)" then .error "unmatched $)"
  else if t == "$[" then .error "INCLUDE_IN_STREAM: $[ include is not supported in stream stdin mode"
  else
    if t == "$]" then .error "A \"$[\" is required before \"$]\""
    else if !isKeywordToken t && t.toList.contains '$' then .error s!"token {t} contains \"$\" but is not a keyword in <stdin>"
    else
      let st :=
        if t == "${" then { st with depth := st.depth + 1 }
        else if t == "$}" then (if st.depth > 0 then { st with depth := st.depth - 1 } else st)
        else st
      .ok (st, some t)

/-- Process one complete statement given by its tokens (same logic as runCheckDb). -/
def IncSt.statement (st : IncSt) (words : Array String) : IO IncSt := do
  let t := words[0]!
  -- Move the tables out of `st` so each is uniquely owned here. Otherwise every insert below
  -- copies the whole shared table, which made stdin mode quadratic in the library size.
  let mut intern := st.intern
  let mut axCount := st.axCount
  let mut declLabels := st.declLabels
  let mut declSyms := st.declSyms
  let mut varType := st.varType
  let st := { st with intern := {}, declLabels := {}, declSyms := {}, varType := {} }
  let mut stmtOpt : Option Stmt := none
  let mut isThmLbl : Option String := none
  let fail := fun (msg : String) => { st with failed := some (99, st.thmCount, msg) }
  if t == "${" || t == "$}" then
    stmtOpt := some (if t == "${" then Stmt.beginScope else Stmt.endScope)
  else if t == "$c" || t == "$v" || t == "$d" then
    let kw := t
    let syms := (words.extract 1 (words.size - 1))
    for tok in syms do
      if tok.startsWith "$" then
        return fail s!"unexpected keyword {tok} inside {kw}"
    if words[words.size - 1]! != "$." then
      return fail s!"missing $. for {kw}"
    if syms.isEmpty then
      return fail s!"empty {kw} statement"
    if kw == "$c" || kw == "$v" then
      for sym in syms do
        if !isValidMathSymbolBytes (tokenByteList sym) then
          return fail s!"invalid math symbol {sym} in {kw}"
        declSyms := declSyms.insert sym true
        if declLabels.contains sym then
          return fail s!"label {sym} has the same name as a math symbol"
    let (ids, intern2) := intern.internSyms syms
    intern := intern2
    stmtOpt := some (if kw == "$c" then Stmt.constDecl ids else if kw == "$v" then Stmt.varDecl ids else Stmt.dvDecl ids)
  else
    if t.startsWith "$" then
      return fail s!"unexpected keyword {t}"
    if words.size < 2 then
      return fail s!"dangling label {t}"
    let lblStr := t
    let kw := words[1]!
    if lblStr == "?" then
      return fail "label cannot be ?"
    if !isValidLabelBytes (tokenByteList lblStr) then
      return fail s!"invalid label {lblStr}: only letters, digits, '_', '-', and '.' are allowed in labels"
    declLabels := declLabels.insert lblStr true
    if declSyms.contains lblStr then
      return fail s!"label {lblStr} has the same name as a math symbol"
    let (lblId, intern2) := intern.internLbl lblStr
    intern := intern2
    if kw == "$f" then
      if words.size != 5 || words[4]! != "$." then
        return fail s!"malformed $f {lblStr}"
      let tcStr := words[2]!
      let vStr := words[3]!
      match varType[vStr]? with
      | some prevTc =>
        if prevTc != tcStr then
          return fail s!"variable {vStr} has type {prevTc} in an earlier $f but type {tcStr} in {lblStr}"
      | none => pure ()
      varType := varType.insert vStr tcStr
      let (tcId, in2) := intern.internSym tcStr
      let (vId, in3) := in2.internSym vStr
      intern := in3
      stmtOpt := some (Stmt.floatDecl lblId tcId vId)
    else if kw == "$e" || kw == "$a" then
      let mut syms : Array String := #[]
      let mut k := 2
      while k < words.size && words[k]! != "$." do
        let tok := words[k]!
        if tok.startsWith "$" then
          return fail s!"unexpected keyword {tok} inside {kw} {lblStr}"
        syms := syms.push tok
        k := k + 1
      if k ≥ words.size then
        return fail s!"missing $. for {kw} {lblStr}"
      let (ids, in2) := intern.internSyms syms
      intern := in2
      if kw == "$a" then axCount := axCount + 1
      stmtOpt := some (if kw == "$e" then Stmt.essDecl lblId ids else Stmt.axiomDecl lblId ids)
    else if kw == "$p" then
      let mut syms : Array String := #[]
      let mut k := 2
      while k < words.size && words[k]! != "$=" do
        let tok := words[k]!
        if tok.startsWith "$" then
          return fail s!"unexpected keyword {tok} inside $p {lblStr} statement"
        syms := syms.push tok
        k := k + 1
      if k ≥ words.size then
        return fail s!"missing $= for $p {lblStr}"
      k := k + 1
      let (exprIds, in2) := intern.internSyms syms
      intern := in2
      if k ≥ words.size then
        return fail s!"missing proof for $p {lblStr}"
      let mut proofData : ProofData := ProofData.normal []
      if words[k]! == "(" then
        k := k + 1
        let mut plbls : Array String := #[]
        while k < words.size && words[k]! != ")" do
          let tok := words[k]!
          if tok.startsWith "$" then
            return fail s!"unexpected keyword {tok} inside compressed labels of {lblStr}"
          plbls := plbls.push tok
          k := k + 1
        if k ≥ words.size then
          return fail s!"missing ) in compressed proof of {lblStr}"
        k := k + 1
        let mut codeToks : Array String := #[]
        while k < words.size && words[k]! != "$." do
          let tok := words[k]!
          if tok.startsWith "$" then
            return fail s!"unexpected keyword {tok} inside compressed code of {lblStr}"
          codeToks := codeToks.push tok
          k := k + 1
        if k ≥ words.size then
          return fail s!"missing $. in compressed proof of {lblStr}"
        let (plblIds, in3) := intern.internLbls plbls
        intern := in3
        proofData := ProofData.compressed plblIds (stringsToCodeBytes codeToks)
      else
        let mut psteps : Array String := #[]
        while k < words.size && words[k]! != "$." do
          let tok := words[k]!
          if tok.startsWith "$" then
            return fail s!"unexpected keyword {tok} inside normal proof of {lblStr}"
          psteps := psteps.push tok
          k := k + 1
        if k ≥ words.size then
          return fail s!"missing $. in normal proof of {lblStr}"
        let (pstepIds, in3) := intern.internLbls psteps
        intern := in3
        proofData := ProofData.normal pstepIds
      isThmLbl := some lblStr
      stmtOpt := some (Stmt.provableDecl lblId exprIds proofData)
    else
      return fail s!"unknown statement keyword {kw} after label {lblStr}"
  let st := { st with intern := intern, axCount := axCount, declLabels := declLabels, declSyms := declSyms, varType := varType }
  match stmtOpt with
  | none => return st
  | some stm =>
    match stepStmt st.db stm with
    | DbRes.err code cnt =>
      let lblInfo := isThmLbl.getD "<decl>"
      let now ← IO.monoMsNow
      IO.println s!"THM\t{st.thmCount + 1}\t{lblInfo}\tREFUSED\t{now - st.tStart}\t{code}"
      (← IO.getStdout).flush
      return { st with failed := some (code, cnt, s!"kernel rejected at {lblInfo} with code {code}") }
    | DbRes.ok db2 =>
      match isThmLbl with
      | some lblStr =>
        let n := st.thmCount + 1
        let now ← IO.monoMsNow
        IO.println s!"THM\t{n}\t{lblStr}\tCHECKED_SO_FAR\t{now - st.tStart}"
        (← IO.getStdout).flush
        return { st with db := db2, thmCount := n }
      | none => return { st with db := db2 }

/-- Feed preprocessed tokens; run every statement that is complete.
    Uses a cursor into `pending` instead of copying the remaining tokens with extract after
    every statement (the old version copied the rest of the chunk once per statement). -/
def IncSt.drain (st0 : IncSt) (eof : Bool) : IO IncSt := do
  let mut st := st0
  let mut pos : Nat := 0
  let mut go := true
  while go && st.failed.isNone do
    let p := st.pending
    if pos >= p.size then
      go := false
    else
      let t := p[pos]!
      if t == "${" || t == "$}" then
        pos := pos + 1
        st ← st.statement #[t]
      else
        let mut j := pos
        while j < p.size && p[j]! != "$." do
          j := j + 1
        if j < p.size then
          let words := p.extract pos (j + 1)
          pos := j + 1
          st ← st.statement words
        else if eof then
          let words := p.extract pos p.size
          pos := p.size
          st ← st.statement words
        else
          go := false
  let p := st.pending
  if pos > 0 then
    st := { st with pending := p.extract pos p.size }
  return st

def runStreamStdin : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut st : IncSt := { tStart := t0 }
  let mut carry : ByteArray := ByteArray.empty
  let mut offset : Nat := 0
  let mut readErr : Option String := none
  let mut eof := false
  while !eof && readErr.isNone && st.failed.isNone do
    let chunk ← stdin.read 65536
    if chunk.size == 0 then
      eof := true
    let mut buf := carry ++ chunk
    for j in [:chunk.size] do
      let b := chunk[j]!
      let ok := b == 9 || b == 10 || b == 12 || b == 13 || (b ≥ 32 && b ≤ 126)
      if !ok && readErr.isNone then
        readErr := some s!"invalid non-ASCII or control byte {b.toNat} at offset {offset + j} in <stdin>"
    offset := offset + chunk.size
    let n := buf.size
    let mut i := 0
    let mut raws : Array String := #[]
    while i < n do
      while i < n && isWsByte buf[i]! do
        i := i + 1
      let start := i
      while i < n && !isWsByte buf[i]! do
        i := i + 1
      if start < i then
        if i == n && !eof then
          i := start
          break
        match String.fromUTF8? (buf.extract start i) with
        | some s => raws := raws.push s
        | none => raws := raws.push "<NON_UTF8>"
    carry := if i < n then buf.extract i n else ByteArray.empty
    buf := ByteArray.empty
    for t in raws do
      if readErr.isNone && st.failed.isNone then
        match st.rawToken t with
        | .error e => readErr := some e
        | .ok (st2, out) =>
          st := st2
          match out with
          | some tok => st := { st with pending := st.pending.push tok }
          | none => pure ()
    if readErr.isNone then
      st ← st.drain false
  if eof && readErr.isNone && st.failed.isNone && st.inComment then
    readErr := some "unclosed comment $("
  if readErr.isNone && st.failed.isNone then
    st ← st.drain true
  let t1 ← IO.monoMsNow
  match readErr with
  | some e =>
    IO.println s!"FAILED\t99\t{st.thmCount}\t{t1 - t0}\t{e}"
    stdout.flush
    return 1
  | none =>
    match st.failed with
    | some (code, cnt, msg) =>
      IO.println s!"FAILED\t{code}\t{cnt}\t{t1 - t0}\t{msg}"
      stdout.flush
      return 1
    | none =>
      let mut clash := false
      for (l, _) in st.declLabels.toList do
        if st.declSyms.contains l then
          clash := true
          IO.println s!"FAILED\t99\t{st.thmCount}\t{t1 - t0}\tlabel {l} has the same name as a math symbol"
      if clash then
        stdout.flush
        return 1
      match checkDatabaseAux [] st.db with
      | DbRes.err code cnt =>
        IO.println s!"FAILED\t{code}\t{cnt}\t{t1 - t0}\tunclosed scope at EOF (code {code})"
        stdout.flush
        return 1
      | DbRes.ok _ =>
        IO.println s!"DONE\t{st.thmCount}\t{st.axCount}\t{t1 - t0}"
        stdout.flush
        return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | "--blake3" :: file :: _ =>
    let bytes ← IO.FS.readBinFile (System.FilePath.mk file)
    IO.println (Blake3.hashBytes bytes)
    return 0
  | "--check-db" :: file :: rest =>
    let mut limit : Option Nat := none
    let mut milestones := false
    let mut expectKappa : Option String := none
    let mut expectTheorems : Option (List String) := none
    let mut cur := rest
    while !cur.isEmpty do
      match cur with
      | "--limit" :: nStr :: tl =>
        limit := nStr.toNat?
        cur := tl
      | "--milestones" :: tl =>
        milestones := true
        cur := tl
      | "--expect-kappa" :: k :: tl =>
        expectKappa := some k
        cur := tl
      | "--expect-theorems" :: csv :: tl =>
        let list := if csv == "" then [] else (csv.splitOn ",").filter (· ≠ "")
        expectTheorems := some list
        cur := tl
      | _ :: tl => cur := tl
      | [] => break
    let t0 ← IO.monoMsNow
    let filePath := System.FilePath.mk file
    -- Exact-byte kappa computed in-process in pure Lean (no external subprocess).
    let actualKappa ← computeFileKappa filePath
    match expectKappa with
    | some expK =>
      if actualKappa != expK then
        let t1 ← IO.monoMsNow
        let rss ← readPeakRssKiB
        IO.println s!"UNDECIDED\t0\t0\t{t1 - t0}\t{rss}\t{actualKappa}\texpected kappa {expK}, got {actualKappa}"
        return 3
    | none => pure ()
    match ← runCheckDb filePath limit milestones with
    | .ok (thms, axs, thmLabels) =>
      let t1 ← IO.monoMsNow
      let rss ← readPeakRssKiB
      match expectTheorems with
      | some expList =>
        if thmLabels.toList != expList then
          IO.println s!"UNDECIDED\t{thms}\t{axs}\t{t1 - t0}\t{rss}\t{actualKappa}\texpected {expList.length} theorems, got {thms}"
          return 3
      | none => pure ()
      if thms == 0 then
        IO.println s!"VALID_NO_THEOREMS\t0\t{axs}\t{t1 - t0}\t{rss}\t{actualKappa}\tvalid file, 0 theorems"
        return 0
      IO.println s!"OK\t{thms}\t{axs}\t{t1 - t0}\t{rss}\t{actualKappa}"
      return 0
    | .error (code, cnt, msg) =>
      let t1 ← IO.monoMsNow
      let rss ← readPeakRssKiB
      IO.println s!"ERR\t{code}\t{cnt}\t{t1 - t0}\t{rss}\t{actualKappa}\t{msg}"
      return 1
  | "--batch-check" :: manifestPath :: _ =>
    let txt ← IO.FS.readFile (System.FilePath.mk manifestPath)
    let lines := (txt.splitOn "\n").filter (· ≠ "")
    for line in lines do
      match ← runCheckDb (System.FilePath.mk line) none false with
      | .ok (thms, _, _) =>
        if thms == 0 then
          IO.println s!"{line}\tVALID_NO_THEOREMS\t0\t0"
        else
          IO.println s!"{line}\tOK\t0\t{thms}"
      | .error (code, cnt, _) => IO.println s!"{line}\tERR\t{code}\t{cnt}"
    return 0
  | "--stream-stdin" :: _ =>
    runStreamStdin
  | "--serve" :: _ =>
    -- Line protocol on stdin, verdicts from stepStmt (generated from the LexLean model).
    --   CHECK <path> [FROM n]   print THM lines for theorems after index n, then DONE/FAILED
    --   QUIT
    let stdin ← IO.getStdin
    let stdout ← IO.getStdout
    let mut quit := false
    while !quit do
      let line ← stdin.getLine
      if line.isEmpty then
        quit := true
      else
        let parts := (line.trimAscii.toString.splitOn " ").filter (· ≠ "")
        match parts with
        | ["QUIT"] => quit := true
        | "CHECK" :: path :: rest =>
          let emitFrom := match rest with
            | ["FROM", n] => n.toNat?.getD 0
            | _ => 0
          let t0 ← IO.monoMsNow
          match ← runCheckDb (System.FilePath.mk path) none false true emitFrom with
          | .ok (thms, axs, _) =>
            let t1 ← IO.monoMsNow
            IO.println s!"DONE\t{thms}\t{axs}\t{t1 - t0}"
          | .error (code, cnt, msg) =>
            let t1 ← IO.monoMsNow
            IO.println s!"FAILED\t{code}\t{cnt}\t{t1 - t0}\t{msg}"
          stdout.flush
        | _ =>
          IO.println "BAD_COMMAND"
          stdout.flush
    return 0
  | "--emit-theorems" :: file :: _ =>
    match ← runCheckDb (System.FilePath.mk file) none false true 0 with
    | .ok (thms, axs, _) => IO.println s!"DONE\t{thms}\t{axs}"; return 0
    | .error (code, cnt, msg) => IO.println s!"FAILED\t{code}\t{cnt}\t{msg}"; return 1
  | _ =>
    IO.eprintln "Usage: mm-runner --check-db <file.mm> [--limit N] [--milestones] [--expect-kappa K] [--expect-theorems L1,L2] | --batch-check <manifest.txt> | --blake3 <file>"
    return 2

end MmHost

public def main (args : List String) : IO UInt32 := MmHost.main args
