module

public import Erdos1066.Lower19_72_CertRule_FastCorner

@[expose] public section

/-!
# Compact Definitional Abbreviations for `T16`, `Vec`, `Open6State`, and `MidNtState` (`19 / 72`)

Pure `@[reducible]` `abbrev` aliases (zero kernel axioms, definitionally equal to `T16.n`,
`T16.l`, `Vec.c`, `Open6State.mk`, and `MidNtState.mk`) eliminating repeated trailing-default
leaves and boilerplate constructors across all sharded `CertRule_*_D*.lean` modules.
-/

namespace Erdos1066.Lower19_72.CertRuleFastCompact

open Erdos1066.Lower19_72.DPRun (State10)
open Erdos1066.Lower19_72.DPCorner (Open6State DP6 MidNtState DPMidNt)
open Erdos1066.Lower19_72.CertRuleNat (T16 Vec)

-- Shared default leaf singletons
abbrev z0 : T16 Nat := .l 0
abbrev ze : T16 Vec := .l .e
abbrev zl : T16 (List Nat) := .l []
abbrev zp : T16 (List Nat) := .l [0]
abbrev zL : T16 (List (Nat × Nat)) := .l []
abbrev z6 : T16 (List DP6) := .l []
abbrev zM : T16 (List DPMidNt) := .l []
abbrev zB : T16 Bool := .l false

-- Generic trailing-default internal node helpers (t1..t15)
abbrev t1 {α : Type} (d a0 : T16 α) : T16 α := .n a0 d d d d d d d d d d d d d d d
abbrev t2 {α : Type} (d a0 a1 : T16 α) : T16 α := .n a0 a1 d d d d d d d d d d d d d d
abbrev t3 {α : Type} (d a0 a1 a2 : T16 α) : T16 α := .n a0 a1 a2 d d d d d d d d d d d d d
abbrev t4 {α : Type} (d a0 a1 a2 a3 : T16 α) : T16 α := .n a0 a1 a2 a3 d d d d d d d d d d d d
abbrev t5 {α : Type} (d a0 a1 a2 a3 a4 : T16 α) : T16 α := .n a0 a1 a2 a3 a4 d d d d d d d d d d d
abbrev t6 {α : Type} (d a0 a1 a2 a3 a4 a5 : T16 α) : T16 α := .n a0 a1 a2 a3 a4 a5 d d d d d d d d d d
abbrev t7 {α : Type} (d a0 a1 a2 a3 a4 a5 a6 : T16 α) : T16 α := .n a0 a1 a2 a3 a4 a5 a6 d d d d d d d d d
abbrev t8 {α : Type} (d a0 a1 a2 a3 a4 a5 a6 a7 : T16 α) : T16 α := .n a0 a1 a2 a3 a4 a5 a6 a7 d d d d d d d d
abbrev t9 {α : Type} (d a0 a1 a2 a3 a4 a5 a6 a7 a8 : T16 α) : T16 α := .n a0 a1 a2 a3 a4 a5 a6 a7 a8 d d d d d d d
abbrev t10 {α : Type} (d a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : T16 α) : T16 α := .n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 d d d d d d
abbrev t11 {α : Type} (d a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : T16 α) : T16 α := .n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 d d d d d
abbrev t12 {α : Type} (d a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : T16 α) : T16 α := .n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 d d d d
abbrev t13 {α : Type} (d a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : T16 α) : T16 α := .n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 d d d
abbrev t14 {α : Type} (d a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : T16 α) : T16 α := .n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 d d
abbrev t15 {α : Type} (d a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : T16 α) : T16 α := .n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 d

-- Leaf-row helpers for Nat (default 0)
abbrev n1 (a0 : Nat) : T16 Nat := .n (.l a0) z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0
abbrev n2 (a0 a1 : Nat) : T16 Nat := .n (.l a0) (.l a1) z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0
abbrev n3 (a0 a1 a2 : Nat) : T16 Nat := .n (.l a0) (.l a1) (.l a2) z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0
abbrev n4 (a0 a1 a2 a3 : Nat) : T16 Nat := .n (.l a0) (.l a1) (.l a2) (.l a3) z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0
abbrev n5 (a0 a1 a2 a3 a4 : Nat) : T16 Nat := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0
abbrev n6 (a0 a1 a2 a3 a4 a5 : Nat) : T16 Nat := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) z0 z0 z0 z0 z0 z0 z0 z0 z0 z0
abbrev n7 (a0 a1 a2 a3 a4 a5 a6 : Nat) : T16 Nat := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) z0 z0 z0 z0 z0 z0 z0 z0 z0
abbrev n8 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : T16 Nat := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) z0 z0 z0 z0 z0 z0 z0 z0
abbrev n9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Nat) : T16 Nat := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) z0 z0 z0 z0 z0 z0 z0
abbrev n10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat) : T16 Nat := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) z0 z0 z0 z0 z0 z0
abbrev n11 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) : T16 Nat := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) z0 z0 z0 z0 z0
abbrev n12 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : T16 Nat := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) z0 z0 z0 z0
abbrev n13 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) : T16 Nat := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) (.l a12) z0 z0 z0
abbrev n14 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Nat) : T16 Nat := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) (.l a12) (.l a13) z0 z0
abbrev n15 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) : T16 Nat := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) (.l a12) (.l a13) (.l a14) z0
abbrev n16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Nat) : T16 Nat := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) (.l a12) (.l a13) (.l a14) (.l a15)

-- Leaf-row helpers for List Nat (default [])
abbrev m1 (a0 : List Nat) : T16 (List Nat) := .n (.l a0) zl zl zl zl zl zl zl zl zl zl zl zl zl zl zl
abbrev m2 (a0 a1 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) zl zl zl zl zl zl zl zl zl zl zl zl zl zl
abbrev m3 (a0 a1 a2 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) zl zl zl zl zl zl zl zl zl zl zl zl zl
abbrev m4 (a0 a1 a2 a3 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) zl zl zl zl zl zl zl zl zl zl zl zl
abbrev m5 (a0 a1 a2 a3 a4 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) zl zl zl zl zl zl zl zl zl zl zl
abbrev m6 (a0 a1 a2 a3 a4 a5 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) zl zl zl zl zl zl zl zl zl zl
abbrev m7 (a0 a1 a2 a3 a4 a5 a6 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) zl zl zl zl zl zl zl zl zl
abbrev m8 (a0 a1 a2 a3 a4 a5 a6 a7 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) zl zl zl zl zl zl zl zl
abbrev m9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) zl zl zl zl zl zl zl
abbrev m10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) zl zl zl zl zl zl
abbrev m11 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) zl zl zl zl zl
abbrev m12 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) zl zl zl zl
abbrev m13 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) (.l a12) zl zl zl
abbrev m14 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) (.l a12) (.l a13) zl zl
abbrev m15 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) (.l a12) (.l a13) (.l a14) zl
abbrev m16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) (.l a12) (.l a13) (.l a14) (.l a15)

-- Leaf-row helpers for List Nat (default [0])
abbrev p1 (a0 : List Nat) : T16 (List Nat) := .n (.l a0) zp zp zp zp zp zp zp zp zp zp zp zp zp zp zp
abbrev p2 (a0 a1 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) zp zp zp zp zp zp zp zp zp zp zp zp zp zp
abbrev p3 (a0 a1 a2 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) zp zp zp zp zp zp zp zp zp zp zp zp zp
abbrev p4 (a0 a1 a2 a3 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) zp zp zp zp zp zp zp zp zp zp zp zp
abbrev p5 (a0 a1 a2 a3 a4 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) zp zp zp zp zp zp zp zp zp zp zp
abbrev p6 (a0 a1 a2 a3 a4 a5 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) zp zp zp zp zp zp zp zp zp zp
abbrev p7 (a0 a1 a2 a3 a4 a5 a6 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) zp zp zp zp zp zp zp zp zp
abbrev p8 (a0 a1 a2 a3 a4 a5 a6 a7 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) zp zp zp zp zp zp zp zp
abbrev p9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) zp zp zp zp zp zp zp
abbrev p10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) zp zp zp zp zp zp
abbrev p11 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) zp zp zp zp zp
abbrev p12 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) zp zp zp zp
abbrev p13 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) (.l a12) zp zp zp
abbrev p14 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) (.l a12) (.l a13) zp zp
abbrev p15 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) (.l a12) (.l a13) (.l a14) zp
abbrev p16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : List Nat) : T16 (List Nat) := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) (.l a12) (.l a13) (.l a14) (.l a15)

-- Leaf-row helpers for Vec (default .e)
abbrev w1 (a0 : Vec) : T16 Vec := .n (.l a0) ze ze ze ze ze ze ze ze ze ze ze ze ze ze ze
abbrev w2 (a0 a1 : Vec) : T16 Vec := .n (.l a0) (.l a1) ze ze ze ze ze ze ze ze ze ze ze ze ze ze
abbrev w3 (a0 a1 a2 : Vec) : T16 Vec := .n (.l a0) (.l a1) (.l a2) ze ze ze ze ze ze ze ze ze ze ze ze ze
abbrev w4 (a0 a1 a2 a3 : Vec) : T16 Vec := .n (.l a0) (.l a1) (.l a2) (.l a3) ze ze ze ze ze ze ze ze ze ze ze ze
abbrev w5 (a0 a1 a2 a3 a4 : Vec) : T16 Vec := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) ze ze ze ze ze ze ze ze ze ze ze
abbrev w6 (a0 a1 a2 a3 a4 a5 : Vec) : T16 Vec := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) ze ze ze ze ze ze ze ze ze ze
abbrev w7 (a0 a1 a2 a3 a4 a5 a6 : Vec) : T16 Vec := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) ze ze ze ze ze ze ze ze ze
abbrev w8 (a0 a1 a2 a3 a4 a5 a6 a7 : Vec) : T16 Vec := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) ze ze ze ze ze ze ze ze
abbrev w9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Vec) : T16 Vec := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) ze ze ze ze ze ze ze
abbrev w10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Vec) : T16 Vec := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) ze ze ze ze ze ze
abbrev w11 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Vec) : T16 Vec := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) ze ze ze ze ze
abbrev w12 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Vec) : T16 Vec := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) ze ze ze ze
abbrev w13 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Vec) : T16 Vec := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) (.l a12) ze ze ze
abbrev w14 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Vec) : T16 Vec := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) (.l a12) (.l a13) ze ze
abbrev w15 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Vec) : T16 Vec := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) (.l a12) (.l a13) (.l a14) ze
abbrev w16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Vec) : T16 Vec := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) (.l a12) (.l a13) (.l a14) (.l a15)

-- Leaf-row helpers for Bool (default false)
abbrev b1 (a0 : Bool) : T16 Bool := .n (.l a0) zB zB zB zB zB zB zB zB zB zB zB zB zB zB zB
abbrev b2 (a0 a1 : Bool) : T16 Bool := .n (.l a0) (.l a1) zB zB zB zB zB zB zB zB zB zB zB zB zB zB
abbrev b3 (a0 a1 a2 : Bool) : T16 Bool := .n (.l a0) (.l a1) (.l a2) zB zB zB zB zB zB zB zB zB zB zB zB zB
abbrev b4 (a0 a1 a2 a3 : Bool) : T16 Bool := .n (.l a0) (.l a1) (.l a2) (.l a3) zB zB zB zB zB zB zB zB zB zB zB zB
abbrev b5 (a0 a1 a2 a3 a4 : Bool) : T16 Bool := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) zB zB zB zB zB zB zB zB zB zB zB
abbrev b6 (a0 a1 a2 a3 a4 a5 : Bool) : T16 Bool := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) zB zB zB zB zB zB zB zB zB zB
abbrev b7 (a0 a1 a2 a3 a4 a5 a6 : Bool) : T16 Bool := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) zB zB zB zB zB zB zB zB zB
abbrev b8 (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) : T16 Bool := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) zB zB zB zB zB zB zB zB
abbrev b9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bool) : T16 Bool := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) zB zB zB zB zB zB zB
abbrev b10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bool) : T16 Bool := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) zB zB zB zB zB zB
abbrev b11 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bool) : T16 Bool := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) zB zB zB zB zB
abbrev b12 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Bool) : T16 Bool := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) zB zB zB zB
abbrev b13 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Bool) : T16 Bool := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) (.l a12) zB zB zB
abbrev b14 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Bool) : T16 Bool := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) (.l a12) (.l a13) zB zB
abbrev b15 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Bool) : T16 Bool := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) (.l a12) (.l a13) (.l a14) zB
abbrev b16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Bool) : T16 Bool := .n (.l a0) (.l a1) (.l a2) (.l a3) (.l a4) (.l a5) (.l a6) (.l a7) (.l a8) (.l a9) (.l a10) (.l a11) (.l a12) (.l a13) (.l a14) (.l a15)

-- Compact Vec constructors (v1..v16)
abbrev v1 (s0 : State10) (x0 : Nat) : Vec := (.c s0 x0 .e)
abbrev v2 (s0 : State10) (x0 : Nat) (s1 : State10) (x1 : Nat) : Vec := (.c s0 x0 (.c s1 x1 .e))
abbrev v3 (s0 : State10) (x0 : Nat) (s1 : State10) (x1 : Nat) (s2 : State10) (x2 : Nat) : Vec := (.c s0 x0 (.c s1 x1 (.c s2 x2 .e)))
abbrev v4 (s0 : State10) (x0 : Nat) (s1 : State10) (x1 : Nat) (s2 : State10) (x2 : Nat) (s3 : State10) (x3 : Nat) : Vec := (.c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 .e))))
abbrev v5 (s0 : State10) (x0 : Nat) (s1 : State10) (x1 : Nat) (s2 : State10) (x2 : Nat) (s3 : State10) (x3 : Nat) (s4 : State10) (x4 : Nat) : Vec := (.c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 (.c s4 x4 .e)))))
abbrev v6 (s0 : State10) (x0 : Nat) (s1 : State10) (x1 : Nat) (s2 : State10) (x2 : Nat) (s3 : State10) (x3 : Nat) (s4 : State10) (x4 : Nat) (s5 : State10) (x5 : Nat) : Vec := (.c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 (.c s4 x4 (.c s5 x5 .e))))))
abbrev v7 (s0 : State10) (x0 : Nat) (s1 : State10) (x1 : Nat) (s2 : State10) (x2 : Nat) (s3 : State10) (x3 : Nat) (s4 : State10) (x4 : Nat) (s5 : State10) (x5 : Nat) (s6 : State10) (x6 : Nat) : Vec := (.c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 (.c s4 x4 (.c s5 x5 (.c s6 x6 .e)))))))
abbrev v8 (s0 : State10) (x0 : Nat) (s1 : State10) (x1 : Nat) (s2 : State10) (x2 : Nat) (s3 : State10) (x3 : Nat) (s4 : State10) (x4 : Nat) (s5 : State10) (x5 : Nat) (s6 : State10) (x6 : Nat) (s7 : State10) (x7 : Nat) : Vec := (.c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 (.c s4 x4 (.c s5 x5 (.c s6 x6 (.c s7 x7 .e))))))))
abbrev v9 (s0 : State10) (x0 : Nat) (s1 : State10) (x1 : Nat) (s2 : State10) (x2 : Nat) (s3 : State10) (x3 : Nat) (s4 : State10) (x4 : Nat) (s5 : State10) (x5 : Nat) (s6 : State10) (x6 : Nat) (s7 : State10) (x7 : Nat) (s8 : State10) (x8 : Nat) : Vec := (.c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 (.c s4 x4 (.c s5 x5 (.c s6 x6 (.c s7 x7 (.c s8 x8 .e)))))))))
abbrev v10 (s0 : State10) (x0 : Nat) (s1 : State10) (x1 : Nat) (s2 : State10) (x2 : Nat) (s3 : State10) (x3 : Nat) (s4 : State10) (x4 : Nat) (s5 : State10) (x5 : Nat) (s6 : State10) (x6 : Nat) (s7 : State10) (x7 : Nat) (s8 : State10) (x8 : Nat) (s9 : State10) (x9 : Nat) : Vec := (.c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 (.c s4 x4 (.c s5 x5 (.c s6 x6 (.c s7 x7 (.c s8 x8 (.c s9 x9 .e))))))))))
abbrev v11 (s0 : State10) (x0 : Nat) (s1 : State10) (x1 : Nat) (s2 : State10) (x2 : Nat) (s3 : State10) (x3 : Nat) (s4 : State10) (x4 : Nat) (s5 : State10) (x5 : Nat) (s6 : State10) (x6 : Nat) (s7 : State10) (x7 : Nat) (s8 : State10) (x8 : Nat) (s9 : State10) (x9 : Nat) (s10 : State10) (x10 : Nat) : Vec := (.c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 (.c s4 x4 (.c s5 x5 (.c s6 x6 (.c s7 x7 (.c s8 x8 (.c s9 x9 (.c s10 x10 .e)))))))))))
abbrev v12 (s0 : State10) (x0 : Nat) (s1 : State10) (x1 : Nat) (s2 : State10) (x2 : Nat) (s3 : State10) (x3 : Nat) (s4 : State10) (x4 : Nat) (s5 : State10) (x5 : Nat) (s6 : State10) (x6 : Nat) (s7 : State10) (x7 : Nat) (s8 : State10) (x8 : Nat) (s9 : State10) (x9 : Nat) (s10 : State10) (x10 : Nat) (s11 : State10) (x11 : Nat) : Vec := (.c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 (.c s4 x4 (.c s5 x5 (.c s6 x6 (.c s7 x7 (.c s8 x8 (.c s9 x9 (.c s10 x10 (.c s11 x11 .e))))))))))))
abbrev v13 (s0 : State10) (x0 : Nat) (s1 : State10) (x1 : Nat) (s2 : State10) (x2 : Nat) (s3 : State10) (x3 : Nat) (s4 : State10) (x4 : Nat) (s5 : State10) (x5 : Nat) (s6 : State10) (x6 : Nat) (s7 : State10) (x7 : Nat) (s8 : State10) (x8 : Nat) (s9 : State10) (x9 : Nat) (s10 : State10) (x10 : Nat) (s11 : State10) (x11 : Nat) (s12 : State10) (x12 : Nat) : Vec := (.c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 (.c s4 x4 (.c s5 x5 (.c s6 x6 (.c s7 x7 (.c s8 x8 (.c s9 x9 (.c s10 x10 (.c s11 x11 (.c s12 x12 .e)))))))))))))
abbrev v14 (s0 : State10) (x0 : Nat) (s1 : State10) (x1 : Nat) (s2 : State10) (x2 : Nat) (s3 : State10) (x3 : Nat) (s4 : State10) (x4 : Nat) (s5 : State10) (x5 : Nat) (s6 : State10) (x6 : Nat) (s7 : State10) (x7 : Nat) (s8 : State10) (x8 : Nat) (s9 : State10) (x9 : Nat) (s10 : State10) (x10 : Nat) (s11 : State10) (x11 : Nat) (s12 : State10) (x12 : Nat) (s13 : State10) (x13 : Nat) : Vec := (.c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 (.c s4 x4 (.c s5 x5 (.c s6 x6 (.c s7 x7 (.c s8 x8 (.c s9 x9 (.c s10 x10 (.c s11 x11 (.c s12 x12 (.c s13 x13 .e))))))))))))))
abbrev v15 (s0 : State10) (x0 : Nat) (s1 : State10) (x1 : Nat) (s2 : State10) (x2 : Nat) (s3 : State10) (x3 : Nat) (s4 : State10) (x4 : Nat) (s5 : State10) (x5 : Nat) (s6 : State10) (x6 : Nat) (s7 : State10) (x7 : Nat) (s8 : State10) (x8 : Nat) (s9 : State10) (x9 : Nat) (s10 : State10) (x10 : Nat) (s11 : State10) (x11 : Nat) (s12 : State10) (x12 : Nat) (s13 : State10) (x13 : Nat) (s14 : State10) (x14 : Nat) : Vec := (.c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 (.c s4 x4 (.c s5 x5 (.c s6 x6 (.c s7 x7 (.c s8 x8 (.c s9 x9 (.c s10 x10 (.c s11 x11 (.c s12 x12 (.c s13 x13 (.c s14 x14 .e)))))))))))))))
abbrev v16 (s0 : State10) (x0 : Nat) (s1 : State10) (x1 : Nat) (s2 : State10) (x2 : Nat) (s3 : State10) (x3 : Nat) (s4 : State10) (x4 : Nat) (s5 : State10) (x5 : Nat) (s6 : State10) (x6 : Nat) (s7 : State10) (x7 : Nat) (s8 : State10) (x8 : Nat) (s9 : State10) (x9 : Nat) (s10 : State10) (x10 : Nat) (s11 : State10) (x11 : Nat) (s12 : State10) (x12 : Nat) (s13 : State10) (x13 : Nat) (s14 : State10) (x14 : Nat) (s15 : State10) (x15 : Nat) : Vec := (.c s0 x0 (.c s1 x1 (.c s2 x2 (.c s3 x3 (.c s4 x4 (.c s5 x5 (.c s6 x6 (.c s7 x7 (.c s8 x8 (.c s9 x9 (.c s10 x10 (.c s11 x11 (.c s12 x12 (.c s13 x13 (.c s14 x14 (.c s15 x15 .e))))))))))))))))

-- Compact Open6State constants (K0..K63, LSB-first: xp, xq, cp, cq, cs, ne)
abbrev K0 : Open6State := ⟨false,false,false,false,false,false⟩
abbrev K1 : Open6State := ⟨true,false,false,false,false,false⟩
abbrev K2 : Open6State := ⟨false,true,false,false,false,false⟩
abbrev K3 : Open6State := ⟨true,true,false,false,false,false⟩
abbrev K4 : Open6State := ⟨false,false,true,false,false,false⟩
abbrev K5 : Open6State := ⟨true,false,true,false,false,false⟩
abbrev K6 : Open6State := ⟨false,true,true,false,false,false⟩
abbrev K7 : Open6State := ⟨true,true,true,false,false,false⟩
abbrev K8 : Open6State := ⟨false,false,false,true,false,false⟩
abbrev K9 : Open6State := ⟨true,false,false,true,false,false⟩
abbrev K10 : Open6State := ⟨false,true,false,true,false,false⟩
abbrev K11 : Open6State := ⟨true,true,false,true,false,false⟩
abbrev K12 : Open6State := ⟨false,false,true,true,false,false⟩
abbrev K13 : Open6State := ⟨true,false,true,true,false,false⟩
abbrev K14 : Open6State := ⟨false,true,true,true,false,false⟩
abbrev K15 : Open6State := ⟨true,true,true,true,false,false⟩
abbrev K16 : Open6State := ⟨false,false,false,false,true,false⟩
abbrev K17 : Open6State := ⟨true,false,false,false,true,false⟩
abbrev K18 : Open6State := ⟨false,true,false,false,true,false⟩
abbrev K19 : Open6State := ⟨true,true,false,false,true,false⟩
abbrev K20 : Open6State := ⟨false,false,true,false,true,false⟩
abbrev K21 : Open6State := ⟨true,false,true,false,true,false⟩
abbrev K22 : Open6State := ⟨false,true,true,false,true,false⟩
abbrev K23 : Open6State := ⟨true,true,true,false,true,false⟩
abbrev K24 : Open6State := ⟨false,false,false,true,true,false⟩
abbrev K25 : Open6State := ⟨true,false,false,true,true,false⟩
abbrev K26 : Open6State := ⟨false,true,false,true,true,false⟩
abbrev K27 : Open6State := ⟨true,true,false,true,true,false⟩
abbrev K28 : Open6State := ⟨false,false,true,true,true,false⟩
abbrev K29 : Open6State := ⟨true,false,true,true,true,false⟩
abbrev K30 : Open6State := ⟨false,true,true,true,true,false⟩
abbrev K31 : Open6State := ⟨true,true,true,true,true,false⟩
abbrev K32 : Open6State := ⟨false,false,false,false,false,true⟩
abbrev K33 : Open6State := ⟨true,false,false,false,false,true⟩
abbrev K34 : Open6State := ⟨false,true,false,false,false,true⟩
abbrev K35 : Open6State := ⟨true,true,false,false,false,true⟩
abbrev K36 : Open6State := ⟨false,false,true,false,false,true⟩
abbrev K37 : Open6State := ⟨true,false,true,false,false,true⟩
abbrev K38 : Open6State := ⟨false,true,true,false,false,true⟩
abbrev K39 : Open6State := ⟨true,true,true,false,false,true⟩
abbrev K40 : Open6State := ⟨false,false,false,true,false,true⟩
abbrev K41 : Open6State := ⟨true,false,false,true,false,true⟩
abbrev K42 : Open6State := ⟨false,true,false,true,false,true⟩
abbrev K43 : Open6State := ⟨true,true,false,true,false,true⟩
abbrev K44 : Open6State := ⟨false,false,true,true,false,true⟩
abbrev K45 : Open6State := ⟨true,false,true,true,false,true⟩
abbrev K46 : Open6State := ⟨false,true,true,true,false,true⟩
abbrev K47 : Open6State := ⟨true,true,true,true,false,true⟩
abbrev K48 : Open6State := ⟨false,false,false,false,true,true⟩
abbrev K49 : Open6State := ⟨true,false,false,false,true,true⟩
abbrev K50 : Open6State := ⟨false,true,false,false,true,true⟩
abbrev K51 : Open6State := ⟨true,true,false,false,true,true⟩
abbrev K52 : Open6State := ⟨false,false,true,false,true,true⟩
abbrev K53 : Open6State := ⟨true,false,true,false,true,true⟩
abbrev K54 : Open6State := ⟨false,true,true,false,true,true⟩
abbrev K55 : Open6State := ⟨true,true,true,false,true,true⟩
abbrev K56 : Open6State := ⟨false,false,false,true,true,true⟩
abbrev K57 : Open6State := ⟨true,false,false,true,true,true⟩
abbrev K58 : Open6State := ⟨false,true,false,true,true,true⟩
abbrev K59 : Open6State := ⟨true,true,false,true,true,true⟩
abbrev K60 : Open6State := ⟨false,false,true,true,true,true⟩
abbrev K61 : Open6State := ⟨true,false,true,true,true,true⟩
abbrev K62 : Open6State := ⟨false,true,true,true,true,true⟩
abbrev K63 : Open6State := ⟨true,true,true,true,true,true⟩

-- Compact MidNtState constants (J0..J31, LSB-first: xpA, xwA, cpA, cwA, ne)
abbrev J0 : MidNtState := ⟨false,false,false,false,false⟩
abbrev J1 : MidNtState := ⟨true,false,false,false,false⟩
abbrev J2 : MidNtState := ⟨false,true,false,false,false⟩
abbrev J3 : MidNtState := ⟨true,true,false,false,false⟩
abbrev J4 : MidNtState := ⟨false,false,true,false,false⟩
abbrev J5 : MidNtState := ⟨true,false,true,false,false⟩
abbrev J6 : MidNtState := ⟨false,true,true,false,false⟩
abbrev J7 : MidNtState := ⟨true,true,true,false,false⟩
abbrev J8 : MidNtState := ⟨false,false,false,true,false⟩
abbrev J9 : MidNtState := ⟨true,false,false,true,false⟩
abbrev J10 : MidNtState := ⟨false,true,false,true,false⟩
abbrev J11 : MidNtState := ⟨true,true,false,true,false⟩
abbrev J12 : MidNtState := ⟨false,false,true,true,false⟩
abbrev J13 : MidNtState := ⟨true,false,true,true,false⟩
abbrev J14 : MidNtState := ⟨false,true,true,true,false⟩
abbrev J15 : MidNtState := ⟨true,true,true,true,false⟩
abbrev J16 : MidNtState := ⟨false,false,false,false,true⟩
abbrev J17 : MidNtState := ⟨true,false,false,false,true⟩
abbrev J18 : MidNtState := ⟨false,true,false,false,true⟩
abbrev J19 : MidNtState := ⟨true,true,false,false,true⟩
abbrev J20 : MidNtState := ⟨false,false,true,false,true⟩
abbrev J21 : MidNtState := ⟨true,false,true,false,true⟩
abbrev J22 : MidNtState := ⟨false,true,true,false,true⟩
abbrev J23 : MidNtState := ⟨true,true,true,false,true⟩
abbrev J24 : MidNtState := ⟨false,false,false,true,true⟩
abbrev J25 : MidNtState := ⟨true,false,false,true,true⟩
abbrev J26 : MidNtState := ⟨false,true,false,true,true⟩
abbrev J27 : MidNtState := ⟨true,true,false,true,true⟩
abbrev J28 : MidNtState := ⟨false,false,true,true,true⟩
abbrev J29 : MidNtState := ⟨true,false,true,true,true⟩
abbrev J30 : MidNtState := ⟨false,true,true,true,true⟩
abbrev J31 : MidNtState := ⟨true,true,true,true,true⟩

end Erdos1066.Lower19_72.CertRuleFastCompact
