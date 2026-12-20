/-
Pure Lean 4 SHA-1, SHA-256, CRLF-to-LF normalization, and Git blob hashing utilities.
-/

namespace ArtinTools

/-- Replace `\r\n` byte pairs with `\n`, matching Python's `data.replace(b"\r\n", b"\n")`. -/
def crlfToLf (input : ByteArray) : ByteArray := Id.run do
  let n := input.size
  let mut out := ByteArray.emptyWithCapacity n
  let mut i := 0
  while i < n do
    let b := input.get! i
    if b == 0x0d && i + 1 < n && input.get! (i + 1) == 0x0a then
      out := out.push 0x0a
      i := i + 2
    else
      out := out.push b
      i := i + 1
  return out

private def rotl32 (x n : UInt32) : UInt32 :=
  (x <<< n) ||| (x >>> (32 - n))

private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def bytesToWordsHex (words : Array UInt32) : String := Id.run do
  let hex := #['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']
  let mut out := ""
  for word in words do
    for s in [:8] do
      let nib := ((word >>> (28 - s * 4).toUInt32) &&& 0xF).toNat
      out := out.push hex[nib]!
  return out

private def padBlock64 (input : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := input.size.toUInt64 * 8
  let rem := (input.size + 1) % 64
  let padZeros := if rem <= 56 then 56 - rem else 120 - rem
  let mut msg := ByteArray.emptyWithCapacity (input.size + 1 + padZeros + 8)
  msg := msg ++ input
  msg := msg.push 0x80
  for _ in [:padZeros] do
    msg := msg.push 0
  for i in [:8] do
    let shift : UInt64 := (7 - i).toUInt64 * 8
    msg := msg.push ((bitLen >>> shift) &&& 0xFF).toUInt8
  return msg

private def readWordBE (msg : ByteArray) (idx : Nat) : UInt32 :=
  ((msg.get! idx).toUInt32 <<< 24) |||
  ((msg.get! (idx + 1)).toUInt32 <<< 16) |||
  ((msg.get! (idx + 2)).toUInt32 <<< 8) |||
  (msg.get! (idx + 3)).toUInt32

/-- Compute lowercase hexadecimal SHA-1 digest of `input`. -/
def sha1Hex (input : ByteArray) : String := Id.run do
  let msg := padBlock64 input
  let mut h0 : UInt32 := 0x67452301
  let mut h1 : UInt32 := 0xEFCDAB89
  let mut h2 : UInt32 := 0x98BADCFE
  let mut h3 : UInt32 := 0x10325476
  let mut h4 : UInt32 := 0xC3D2E1F0
  let mut w := Array.replicate 80 (0 : UInt32)
  let chunks := msg.size / 64
  for c in [:chunks] do
    let base := c * 64
    for i in [:16] do
      w := w.set! i (readWordBE msg (base + i * 4))
    for i in [16:80] do
      w := w.set! i (rotl32 (w[i - 3]! ^^^ w[i - 8]! ^^^ w[i - 14]! ^^^ w[i - 16]!) 1)
    let mut a := h0
    let mut b := h1
    let mut cc := h2
    let mut d := h3
    let mut e := h4
    for i in [:80] do
      let (f, k) :=
        if i < 20 then ((b &&& cc) ||| ((~~~b) &&& d), (0x5A827999 : UInt32))
        else if i < 40 then (b ^^^ cc ^^^ d, (0x6ED9EBA1 : UInt32))
        else if i < 60 then ((b &&& cc) ||| (b &&& d) ||| (cc &&& d), (0x8F1BBCDC : UInt32))
        else (b ^^^ cc ^^^ d, (0xCA62C1D6 : UInt32))
      let temp := rotl32 a 5 + f + e + k + w[i]!
      e := d
      d := cc
      cc := rotl32 b 30
      b := a
      a := temp
    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + cc
    h3 := h3 + d
    h4 := h4 + e
  return bytesToWordsHex #[h0, h1, h2, h3, h4]

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

/-- Compute lowercase hexadecimal SHA-256 digest of `input`. -/
def sha256Hex (input : ByteArray) : String := Id.run do
  let msg := padBlock64 input
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19
  let mut w := Array.replicate 64 (0 : UInt32)
  let chunks := msg.size / 64
  for c in [:chunks] do
    let base := c * 64
    for i in [:16] do
      w := w.set! i (readWordBE msg (base + i * 4))
    for i in [16:64] do
      let x0 := w[i - 15]!
      let x1 := w[i - 2]!
      let s0 := rotr32 x0 7 ^^^ rotr32 x0 18 ^^^ (x0 >>> 3)
      let s1 := rotr32 x1 17 ^^^ rotr32 x1 19 ^^^ (x1 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h0
    let mut b := h1
    let mut cc := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut h := h7
    for i in [:64] do
      let S1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := h + S1 + ch + sha256K[i]! + w[i]!
      let S0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
      let maj := (a &&& b) ^^^ (a &&& cc) ^^^ (b &&& cc)
      let temp2 := S0 + maj
      h := g
      g := f
      f := e
      e := d + temp1
      d := cc
      cc := b
      b := a
      a := temp1 + temp2
    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + cc
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + h
  return bytesToWordsHex #[h0, h1, h2, h3, h4, h5, h6, h7]

/-- Compute Git blob SHA-1 hex digest, optionally normalizing CRLF to LF first. -/
def gitBlobShaHex (input : ByteArray) (normalizeCrlf : Bool := false) : String :=
  let data := if normalizeCrlf then crlfToLf input else input
  let header := s!"blob {data.size}".toUTF8.push 0
  sha1Hex (header ++ data)

end ArtinTools
