# Pinned reference source

This directory holds the EXACT Go source this project models, pinned so the
embedding does not depend on whatever Go toolchain happens to be installed.

    file     crypto/internal/fips140/subtle/constant_time.go
    go       go1.24.7
    sha256   2ff54c8bc9a2c9279df784a255a64d32d298c16d714deedd0457726487fa7aed

The project's Go version of record is go1.24.7. Note that constant_time.go
CHANGED between go1.24.7 and go1.27.3 (sha256 00dedee2...), so a machine with a
newer toolchain will not reproduce this file. tools/gen-kat.sh must verify the
toolchain's copy against the sha above and fail loudly on a mismatch rather than
silently re-baselining.

Derived Lean definitions are built from THIS file, normalized by the documented
separator rule (see NOTES.md), never from a live GOROOT.

## xor.go — pinned, but NOT derived

    file     crypto/internal/fips140/subtle/xor.go
    go       go1.24.7
    sha256   7ee3aa840d46884e788f1fa42fc9d276dd8272fc44f9df3f57bf6467291f13c0

Pinned so the `XORBytes` assessment refers to a fixed text, and for
the same reason as `constant_time.go`: this machine's GOROOT is go1.27.3 and
must not be read instead.

**This file produces NO derived Lean definition, by decision rather than by
omission.** `XORBytes`' body is outside the declared fragment four times over —
function calls, slice expressions, address-of and `||` all have no grammar
constructor, and `tools/normalize-go.py`'s `check_fragment_safe` refuses the
body outright over its `// arch-specific` line comment. All four were measured;
the assessment is in `GoFips140Lean/Fips140/SubtleDerived.lean`'s `XORBytes`
section and the measurements, with exact error text, are in
NOTES.md ("The remaining specs, aliasing over the store model, and `XORBytes`").

So `tools/normalize-go.py` does NOT read this file, and `XORBytes`' Lean
content is the aliasing PRECONDITION (`XORBytes.Pre`), the length rule
(`XORBytes.n`) and a DECLARED model of the arch-specific core
(`XORBytes.result`), not a parse.

What is declared is `Go.Phase2.XorBytes.xorBytesFn` (`GoFips140Lean/Phase2/XorBytes.lean`,
marked `-- GOFIPS`): `XORBytes` without the overlap panic and with the
arch-specific core as the byte loop of the doc comment, a function a program
links as `subtle.XORBytes`. `XORBytes.result` is the reference it is checked
against, on go1.24.7's own results.

Provenance note: `xor.go` is byte-identical across go1.24.0, go1.24.7,
go1.25.0 and go1.27.3, so a newer toolchain WOULD reproduce it. That is a
convenience and not the basis of the pin — the sha above is. The fetch route
was validated by pulling `constant_time.go` from the same `go1.24.7` tag and
reproducing `2ff54c8b…`, the sha already recorded here.

## xor_generic.go — pinned, but NOT derived

    file     crypto/internal/fips140/subtle/xor_generic.go
    go       go1.24.7
    sha256   048d123df7306a2e0cff4ab2ab26992bdca3bebe8352b468485851dcbd56c6f3

The `xorBytes` that `XORBytes` calls under the `purego` tag: `unsafe.Slice`,
a cast of the bytes to `[]uintptr` and a word loop, none of it in the
fragment. Pinned so that the declared stand-in `xorBytesFn` (above) refers
to a fixed text; nothing is derived from it. The copy was taken from the
go1.24.7 GOROOT (its `VERSION` reads `go1.24.7`).

## The Phase 1 files

Every other `.go` file here holds at least one Phase 1 function
(`tools/phase1-set.tsv`) and is pinned for the same reason as
`constant_time.go`. Each sits at its package path below
`crypto/internal/fips140`, so `aes/gcm/gcm.go` is
`crypto/internal/fips140/aes/gcm/gcm.go`; the three files above keep their
flat paths. Each file's sha256, over the original bytes, is recorded in
`tools/manifest.toml`, and `tools/manifest.py` refuses a file that differs.

## math/bits/bits.go — outside fips140

    file     math/bits/bits.go
    go       go1.24.7
    sha256   0956e3586b4cf3f4605382523e55c018d58924bc688982431d6b7cda99d10ecd

The one file here from outside `crypto/internal/fips140`. It sits at its
path below `GOROOT/src` and is marked `std = true` in the manifest. It is
pinned whole, so that `Add64`, `Sub64` and `Mul64`, the three `math/bits`
functions the fiat code calls, are derived from a fixed text. All three are
derived, each translated whole with its signature. `RotateLeft64`, which
sha512's `blockGeneric` calls as a value, is derived too, translated whole
as the link function `bits.RotateLeft64` of the package `bits`. The copy was
taken from a go1.24.13 GOROOT after checking that its sha256 is the
go1.24.7 one above: the file is byte-identical across the two releases.

## internal/byteorder/byteorder.go — outside fips140

    file     internal/byteorder/byteorder.go
    go       go1.24.7
    sha256   c31dade373ba9a6970fdec0943cdf95b2a8ae1f0e057fdd581e50165aca26fbb

Like `math/bits/bits.go`, it sits at its path below `GOROOT/src` and is
marked `std = true` in the manifest. It is pinned whole; only
`LEPutUint64`, which the edwards25519 field's `Element.bytes` calls,
`BEPutUint64`, which sha512's `checkSum` calls, and `BEUint32` and
`BEPutUint32`, which the AES block functions and key expansion call, are
derived, each translated whole as a function of the package `byteorder`
(`byteorder.LEPutUint64`, `byteorder.BEPutUint64`, `byteorder.BEUint32`,
`byteorder.BEPutUint32`). The copy was taken from a go1.24.13 GOROOT after
checking that its sha256 is the go1.24.7 one above, read from the
`go1.24.7` tag: the file is byte-identical across the two releases.

**Skipped: `crypto/internal/fips140deps/byteorder`.** `edwards25519/field`
imports this package, not `internal/byteorder`. It is a forwarding package
(go1.24.7 sha256 `0d162e306577f27a6f0bb14258205abc1a60ab424b6a42620625e897d412a1c3`,
the same in go1.24.13): its `LEPutUint64(b, v)` is the one statement
`byteorder.LEPutUint64(b, v)`, a call of `internal/byteorder`'s function with
the same arguments, and it declares nothing else the field uses. It is not
pinned, and the field's `byteorder.LEPutUint64` is resolved to
`internal/byteorder`'s function under the package name `byteorder`. The
forwarding call is the only step left out; Go's inliner removes it too.

## sha512/sha512block.go

    file     crypto/internal/fips140/sha512/sha512block.go
    go       go1.24.7
    sha256   18407d3a3e353342409d6199eca224dac2d6f660f54c1496aa07f33591e52dc9

The generic SHA-512 block function, `blockGeneric`, and the round constants
`_K`; `sha512block_noasm.go`'s `block` calls it under the `purego` tag (and
on architectures without assembly). Its only import is `math/bits`, for
`RotateLeft64`, which the pinned `math/bits/bits.go` above already holds.
The copy was taken from the go1.24.7 GOROOT that `golang.org/dl/go1.24.7`
installs (its `VERSION` reads `go1.24.7`), not from a go1.24.13 GOROOT.

`blockGeneric` is derived, translated whole as a link function of the
package (with `_K`, a package table), and the file has its
`tools/manifest.toml` entry, which holds the same sha256;
`tools/gen-sha512-kat.sh` reads the pin from there. The other files the
SHA-512 hashing path compiles are pinned too: `sha512/sha512.go` and
`sha512/sha512block_noasm.go` in the manifest, and
`internal/byteorder/byteorder.go` above, which holds `BEAppendUint64`,
`BEUint64` and `BEPutUint64`. `sha512.go` reaches them through the
forwarding package `fips140deps/byteorder`, not copied here but with its
sha256 recorded above, as for `edwards25519/field`. Each was checked
against the go1.24.7 toolchain's own copy and matches its recorded sha256.

## aes/const.go

    file     crypto/internal/fips140/aes/const.go
    go       go1.24.7
    sha256   1e425707426f310a093c92512a88c134f508801dae0326b1deea4c7e135fdf38

The AES constants: the reduction polynomial `poly`, the round-constant
powers `powx`, the two S-boxes `sbox0` and `sbox1`, and the eight 256-word
encryption and decryption tables `te0` to `te3` and `td0` to `td3`. It
holds no function, so it contributes no derived definition of its own; the
tables are the package-level data the pinned `aes_generic.go` reads. It
sits beside the other `aes/` files, which were taken from the same go1.24.7
GOROOT; this copy was too, and matches that toolchain's own file. The
AES block functions reach `BEUint32` and `BEPutUint32` through the
forwarding package `crypto/internal/fips140deps/byteorder`, whose sha256 is
recorded above and whose functions are one-statement calls of
`internal/byteorder`'s, as for the other users of that package.

Of the four `aes/` files the block cipher path is derived from, only
`const.go` carries its sha256 in this file. The other three, `aes.go`,
`aes_generic.go` and `aes_noasm.go`, are pinned in `tools/manifest.toml`
(as `const.go` is too), as the other copied files are: `tools/manifest.py`
checks each copy here against its pin before `tools/normalize-go.py`
generates or checks anything, and `tools/gen-aes-kat.sh` reads the four
pins from the manifest and checks both these copies and the toolchain's
own files against them before it computes the known answers.

## aes/gcm/gcm_generic.go

    file     crypto/internal/fips140/aes/gcm/gcm_generic.go
    go       go1.24.7
    sha256   def1fd72eb31bd265956d1c1cc7212a0debdb0349f6edef349a5901ab3576b00

The generic AES-GCM core: `sealGeneric`, `openGeneric`, `deriveCounterGeneric`,
`gcmCounterCryptGeneric`, `gcmInc32` and `gcmAuthGeneric`, which `gcm_noasm.go`
calls under the `purego` tag. The copy was taken from the go1.24.7 GOROOT
(its `VERSION` reads `go1.24.7`). Its six functions are derived as link
functions of the gcm package (GoFips140Lean/Phase1/AesGcmSrc.lean).

## GCM known-answer inputs: the NIST CAVP archive

    file     gcmtestvectors.zip  (not committed)
    url      https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Algorithm-Validation-Program/documents/mac/gcmtestvectors.zip
    sha256   f9fc479e134cde2980b3bb7cddbcb567b2cd96fd753835243ed067699f26a023

`tools/gen-gcm-cavp.py` reads this archive and writes the selection
`tools/kat/gcm-cavp.tsv`; it refuses any other archive and any other member.
The six members it reads, with their sha256:

    gcmEncryptExtIV128.rsp   30156236f768b0d81e58a3e5bd3bd79ce294cf9ef0ba0a84cf7b869c89ebd9fd
    gcmEncryptExtIV192.rsp   86827942bf67d1c67f34532bd057adf0a41cd911396a36023d9033f89fc6f571
    gcmEncryptExtIV256.rsp   4448b4998c3f58cd9f5542ddf7c573189a721ff3d3ac24cd5177bb4910a787f8
    gcmDecrypt128.rsp        0d1f98d0c9e176ede1f3e85484dd13de92c3436ca97df378ec3481e04c19a732
    gcmDecrypt192.rsp        ca65640844441d58828e29bff87b7ec4571ef6778f4c331fc06697264edb2ffd
    gcmDecrypt256.rsp        ed318735a517d5a85c82d2846c23dcf56e57a352fb0f0a163d9e7617a7bd12ad

## Licence

The files in this directory are copied unmodified from the Go source tree,
go1.24.7, `src/crypto/internal/fips140` (and `src/math/bits` for
`math/bits/bits.go`, `src/internal/byteorder` for
`internal/byteorder/byteorder.go`). They are distributed under the Go
licence (the `LICENSE` file at the root of the Go tree), reproduced here:

    Copyright 2009 The Go Authors.

    Redistribution and use in source and binary forms, with or without
    modification, are permitted provided that the following conditions are
    met:

       * Redistributions of source code must retain the above copyright
    notice, this list of conditions and the following disclaimer.
       * Redistributions in binary form must reproduce the above
    copyright notice, this list of conditions and the following disclaimer
    in the documentation and/or other materials provided with the
    distribution.
       * Neither the name of Google LLC nor the names of its
    contributors may be used to endorse or promote products derived from
    this software without specific prior written permission.

    THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
    "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
    LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
    A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
    OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
    SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
    LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
    DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
    THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
    (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
    OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

The files generated by the fiat-crypto project (`nistec/fiat/*_fiat64.go`
and `edwards25519/scalar_fiat.go`, each headed "Code generated by Fiat
Cryptography") also come under the fiat-crypto licence, as
`crypto/internal/fips140/nistec/fiat/README` in the Go tree states:

    Copyright (c) 2015-2020 The fiat-crypto Authors. All rights reserved.

    Redistribution and use in source and binary forms, with or without
    modification, are permitted provided that the following conditions are
    met:

        1. Redistributions of source code must retain the above copyright
        notice, this list of conditions and the following disclaimer.

    THIS SOFTWARE IS PROVIDED BY the fiat-crypto authors "AS IS"
    AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO,
    THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR
    PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL Berkeley Software Design,
    Inc. BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL,
    EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO,
    PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR
    PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF
    LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING
    NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS
    SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

    The authors are listed at
    https://github.com/mit-plv/fiat-crypto/blob/master/AUTHORS
