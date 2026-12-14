module

public import Erdos1066.Lower19_72_DPPeriodicity

@[expose] public section

/-!
# Pure-Kernel Infinite `0`-Defect Clean-Run Exclusion Certificate (`19 / 72`)

Self-contained pure-kernel (`by rfl`, ZERO `sorry`, ZERO `native_decide`) shift-invariant
`DP10` domination certificate on `V = 258` normalized states and `E = 670` edges
proving every `0`-defect triangular subrun of length `L ≥ 269` contradicts
`MinimalCounterexample19_72.hmin_openNb` (mean score gain `≥ +1/4` per column!).
-/

namespace Erdos1066.Lower19_72.Cert0Def

open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun
open Erdos1066.Lower19_72.DPPeriodicity

/-- Unpack a 10-bit integer into `State10`. -/
def unpackS10 (b : Nat) : State10 :=
  { xp := (b / 1) % 2 == 1
    xq := (b / 2) % 2 == 1
    xt := (b / 4) % 2 == 1
    cp := (b / 8) % 2 == 1
    cq := (b / 16) % 2 == 1
    ct := (b / 32) % 2 == 1
    cs := (b / 64) % 2 == 1
    cr := (b / 128) % 2 == 1
    crPre := (b / 256) % 2 == 1
    ne := (b / 512) % 2 == 1 }

def unpackDP10 (xs : List (Nat × Int)) : DP10 :=
  xs.map (fun kv => (unpackS10 kv.1, kv.2))

/-- `RunKey0`: `(st_km2, st_km1, t_km2_ex, req_next2)` (`0=NONE, 1=2, 2=1L, 3=1R`). -/
structure RunKey0 where
  stKm2 : Nat
  stKm1 : Nat
  tKm2Ex : Bool
  reqNext2 : Bool
  deriving DecidableEq, Repr

def hasR (st : Nat) : Bool := st == 1 || st == 3
def hasL (st : Nat) : Bool := st == 1 || st == 2

/-- Legal `0`-defect column step `(st_k, t_ex, te, rn2)` from `rk`. -/
def stepCol0 (rk : RunKey0) (stK : Nat) (tEx : Bool) (te : Nat) (dp : DP10) : DP10 :=
  let s_km2_op := hasR rk.stKm2 && !rk.tKm2Ex
  let s_km1_op := hasR rk.stKm1 && !tEx
  let r_km1_op := hasL rk.stKm1 && !rk.tKm2Ex
  let r_k_op := hasL stK && !tEx
  DP10.stepCol false rk.tKm2Ex tEx false false s_km2_op s_km1_op r_km1_op r_k_op false te 0 dp

structure Node0 where
  rk : RunKey0
  pot : Int
  dp : List (Nat × Int)
  edges : List (Nat × Bool × Nat × Bool × Nat × Int)

inductive Node0Trie where
  | empty : Node0Trie
  | leaf (nd : Node0) : Node0Trie
  | branch (even odd : Node0Trie) : Node0Trie

def Node0Trie.get : Node0Trie → Nat → Option Node0
  | .empty, _ => none
  | .leaf nd, _ => some nd
  | .branch e o, k => if k % 2 == 0 then e.get (k / 2) else o.get (k / 2)

abbrev numNodes : Nat := 258
abbrev certLBound : Nat := 269

def nodeTrie : Node0Trie :=
  (Node0Trie.branch
  (Node0Trie.branch
    (Node0Trie.branch
      (Node0Trie.branch
        (Node0Trie.branch
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.branch
                  (Node0Trie.leaf ⟨{ stKm2 := 0, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 203, [(650, 0), (529, -19)], [(2, true, 2, true, 4, 15), (2, true, 3, false, 5, 15), (3, false, 0, false, 6, 15), (1, true, 2, false, 3, 15)]⟩)
                  (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 41, [(512, -53), (544, -76), (520, -53), (552, -57), (568, -4), (532, -61), (540, -57), (554, 0), (529, -19), (561, -23), (533, -8)], [(1, false, 0, false, 162, 26)]⟩))
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 60, [(512, -60), (520, -53), (568, -15), (532, -76), (540, -57), (554, 0), (529, -19), (533, -23)], [(2, true, 2, true, 57, 15), (2, true, 3, false, 58, 15), (3, false, 0, false, 59, 15), (1, true, 2, false, 129, 15)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 178, [(512, -98), (544, -106), (520, -68), (552, -53), (568, -53), (532, -110), (540, -72), (554, 0), (529, -68), (561, -72), (533, -57)], [(1, false, 0, false, 81, -23)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 125, [(512, -86), (544, -110), (520, -53), (552, -57), (568, -68), (532, -114), (540, -76), (554, 0), (529, -57), (561, -72), (533, -61)], [(3, false, 0, false, 74, -23)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 119, [(512, -68), (520, -53), (568, -53), (532, -72), (540, -38), (554, 0), (529, -38), (533, -23)], [(2, true, 2, true, 114, 11), (2, true, 3, false, 50, 11), (3, false, 0, false, 163, 11), (1, true, 2, false, 137, 11)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 88, [(512, -64), (544, -95), (520, -53), (552, -57), (568, -38), (532, -76), (540, -76), (554, 0), (529, -19), (561, -42), (533, -23)], [(3, false, 0, false, 60, 15)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 0, [(512, -38), (520, -53), (568, -4), (532, -61), (540, -57), (554, 0), (529, -4), (533, -8)], [(1, false, 0, false, 30, 30)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 47, [(512, -53), (544, -76), (520, -53), (552, -57), (568, -19), (532, -57), (540, -57), (554, 0), (529, -19), (561, -23), (533, -4)], [(2, true, 2, true, 44, 30), (2, true, 3, false, 45, 30), (3, false, 0, false, 73, 30), (1, true, 2, false, 228, 30)]⟩))))
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 50, [(512, -34), (536, 0), (522, 0), (529, 0)], [(2, true, 3, false, 33, 34), (1, true, 3, false, 38, 34)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 65, [(512, -60), (520, -53), (536, -38), (650, 0), (529, -19)], [(2, true, 2, true, 90, 15), (2, true, 3, false, 91, 15), (3, false, 0, false, 92, 15), (1, true, 2, false, 146, 15)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 101, [(512, -64), (544, -95), (520, -53), (552, -57), (568, -23), (532, -76), (540, -57), (554, 0), (529, -38), (561, -42), (533, -23)], [(1, false, 0, false, 97, 11)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 132, [(512, -75), (544, -106), (520, -64), (552, -53), (568, -34), (532, -106), (540, -87), (554, 0), (529, -49), (561, -53), (533, -53)], [(3, false, 0, false, 101, -15)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 162, [(512, -79), (544, -106), (520, -68), (552, -53), (568, -49), (532, -102), (540, -72), (554, 0), (529, -49), (561, -53), (533, -53)], [(2, true, 2, true, 80, -15), (2, true, 3, false, 232, -15), (3, false, 0, false, 109, -15), (1, true, 2, false, 183, -15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 114, [(512, -71), (520, -53), (568, -30), (532, -75), (540, -38), (554, 0), (529, -38), (533, -23)], [(2, true, 2, true, 238, 11), (2, true, 3, false, 204, 11), (3, false, 0, false, 234, 11), (1, true, 2, false, 177, 11)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 101, [(512, -64), (544, -95), (520, -53), (552, -57), (568, -38), (532, -76), (540, -57), (554, 0), (529, -38), (561, -42), (533, -23)], [(2, true, 2, true, 184, 11), (2, true, 3, false, 50, 11), (3, false, 0, false, 152, 11), (1, true, 2, false, 117, 11)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 169, [(512, -86), (544, -106), (520, -68), (552, -53), (568, -49), (532, -91), (540, -72), (554, 0), (529, -53), (561, -68), (533, -38)], [(2, true, 2, true, 242, -4), (2, true, 3, false, 45, -4), (3, false, 0, false, 196, -4), (1, true, 2, false, 187, -4)]⟩)))))
        (Node0Trie.branch
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 203, [(520, -53), (536, -53), (522, 0)], [(2, true, 3, false, 18, -19), (1, true, 3, false, 23, -19)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 41, [(512, -53), (576, -76), (520, -53), (584, -57), (600, -4), (522, 0), (586, -4), (529, -19), (593, -23)], [(2, true, 3, false, 116, 15), (1, true, 2, false, 115, 15)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 169, [(512, -94), (544, -106), (520, -68), (552, -53), (568, -68), (532, -129), (540, -91), (554, 0), (529, -68), (561, -72), (533, -76)], [(3, false, 0, false, 74, -34)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 75, [(512, -67), (520, -53), (568, -15), (532, -80), (540, -57), (554, 0), (529, -23), (533, -27)], [(3, false, 0, false, 60, 11), (1, false, 0, false, 201, 11)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 91, [(512, -83), (544, -106), (520, -68), (552, -53), (568, -87), (532, -72), (540, -72), (554, 0), (529, -34), (561, -72), (533, -19)], [(1, false, 0, false, 67, 15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 132, [(512, -75), (544, -106), (520, -64), (552, -53), (568, -34), (532, -87), (540, -68), (554, 0), (529, -49), (561, -53), (533, -34)], [(2, true, 2, true, 170, 0), (2, true, 3, false, 209, 0), (3, false, 0, false, 174, 0), (1, true, 2, false, 169, 0)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 167, [(512, -87), (520, -53), (536, -68), (522, 0), (529, -49)], [(2, true, 3, false, 105, -15), (1, true, 3, false, 55, -15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 101, [(512, -64), (544, -95), (520, -53), (552, -57), (568, -23), (532, -95), (540, -76), (554, 0), (529, -38), (561, -42), (533, -42)], [(3, false, 0, false, 166, -4)]⟩))))
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 110, [(512, -49), (544, -72), (568, -15), (532, -53), (554, -15), (529, -15), (561, -19), (533, 0)], [(2, true, 2, true, 44, 34), (2, true, 3, false, 45, 34), (3, false, 0, false, 46, 34), (1, true, 2, false, 43, 34)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 144, [(512, -75), (576, -106), (520, -68), (584, -53), (600, -49), (522, -15), (586, 0), (529, -49), (593, -53)], [(2, true, 3, false, 155, -15), (1, true, 2, false, 98, -15)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 82, [(512, -68), (520, -53), (536, -53), (650, 0), (529, -19)], [(2, true, 2, true, 90, 15), (2, true, 3, false, 91, 15), (3, false, 0, false, 92, 15), (1, true, 2, false, 89, 15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 110, [(512, -53), (520, -68), (568, 0), (532, -57), (540, -53), (554, -15), (529, -19), (533, -4)], [(2, true, 2, true, 40, 30), (2, true, 3, false, 41, 30), (3, false, 0, false, 42, 30), (1, true, 2, false, 39, 30)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 142, [(512, -83), (544, -110), (520, -53), (552, -57), (568, -53), (532, -106), (540, -57), (554, 0), (529, -53), (561, -57), (533, -57)], [(2, true, 2, true, 77, -19), (2, true, 3, false, 106, -19), (3, false, 0, false, 172, -19), (1, true, 2, false, 78, -19)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 130, [(512, -75), (544, -106), (520, -68), (552, -53), (568, -49), (532, -91), (540, -72), (554, 0), (529, -49), (561, -53), (533, -38)], [(1, false, 0, false, 188, -4)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 126, [(512, -71), (544, -106), (520, -68), (552, -53), (568, -38), (532, -76), (540, -72), (554, 0), (529, -38), (561, -53), (533, -23)], [(1, false, 0, false, 127, 11)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 172, [(512, -86), (576, -91), (520, -68), (584, -53), (600, -53), (522, -15), (586, 0), (529, -49), (593, -38)], [(2, true, 3, false, 62, -15), (1, true, 2, false, 236, -15)]⟩))))))
      (Node0Trie.branch
        (Node0Trie.branch
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 203, [(520, -53), (568, -53), (540, -57), (554, 0)], [(1, false, 0, false, 15, -38)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 126, [(512, -75), (544, -87), (520, -68), (552, -53), (568, -49), (532, -72), (540, -72), (554, 0), (529, -34), (561, -34), (533, -19)], [(2, true, 2, true, 64, 15), (2, true, 3, false, 65, 15), (3, false, 0, false, 66, 15), (1, true, 2, false, 63, 15)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 24, [(512, -53), (520, -53), (536, -19), (650, 0), (529, -19)], [(2, true, 2, true, 148, 15), (2, true, 3, false, 36, 15), (3, false, 0, false, 37, 15), (1, true, 2, false, 249, 15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 152, [(512, -86), (576, -106), (520, -68), (584, -53), (600, -38), (522, -15), (586, 0), (529, -53), (593, -57)], [(2, true, 3, false, 200, -19), (1, true, 2, false, 247, -19)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 52, [(512, -68), (520, -53), (568, -72), (532, -95), (540, -76), (554, 0), (529, -19), (533, -42)], [(3, false, 0, false, 60, 15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 142, [(512, -79), (544, -106), (520, -68), (552, -53), (568, -38), (532, -91), (540, -57), (554, 0), (529, -53), (561, -57), (533, -38)], [(1, false, 0, false, 227, -4)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 124, [(512, -83), (520, -53), (568, -34), (532, -106), (540, -57), (554, 0), (529, -53), (533, -57)], [(2, true, 2, true, 159, -19), (2, true, 3, false, 106, -19), (3, false, 0, false, 172, -19), (1, true, 2, false, 224, -19)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 166, [(512, -83), (544, -106), (520, -68), (552, -53), (568, -68), (532, -91), (540, -72), (554, 0), (529, -53), (561, -72), (533, -38)], [(2, true, 2, true, 49, -4), (2, true, 3, false, 50, -4), (3, false, 0, false, 185, -4), (1, true, 2, false, 187, -4)]⟩))))
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 50, [(512, -34), (568, 0), (532, -57), (554, 0), (529, 0), (533, -4)], [(1, false, 0, false, 30, 34)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 83, [(512, -68), (520, -53), (568, -53), (532, -76), (540, -57), (554, 0), (529, -19), (533, -23)], [(1, false, 0, false, 67, 15)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 92, [(512, -64), (520, -53), (536, -34), (650, 0), (529, -34)], [(2, true, 2, true, 87, 0), (2, true, 3, false, 36, 0), (3, false, 0, false, 37, 0), (1, true, 2, false, 239, 0)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 187, [(512, -87), (544, -110), (520, -53), (552, -57), (568, -68), (532, -106), (540, -57), (554, 0), (529, -68), (561, -72), (533, -53)], [(2, true, 2, true, 157, -19), (2, true, 3, false, 222, -19), (3, false, 0, false, 235, -19), (1, true, 2, false, 210, -19)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 102, [(512, -64), (520, -53), (568, -34), (532, -87), (540, -57), (554, 0), (529, -34), (533, -38)], [(1, false, 0, false, 95, 0)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 109, [(512, -78), (544, -91), (520, -64), (552, -53), (568, -30), (532, -72), (540, -68), (554, 0), (529, -34), (561, -38), (533, -19)], [(2, true, 2, true, 124, 15), (2, true, 3, false, 65, 15), (3, false, 0, false, 66, 15), (1, true, 2, false, 182, 15)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 100, [(512, -68), (520, -53), (568, -34), (532, -80), (540, -57), (554, 0), (529, -23), (533, -27)], [(3, false, 0, false, 60, 11), (1, false, 0, false, 97, 11)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 151, [(512, -82), (520, -53), (536, -38), (650, 0), (529, -38)], [(2, true, 2, true, 148, -4), (2, true, 3, false, 91, -4), (3, false, 0, false, 92, -4), (1, true, 2, false, 34, -4)]⟩)))))
        (Node0Trie.branch
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 50, [(512, -34), (544, -57), (568, 0), (532, -57), (554, 0), (529, 0), (561, -4), (533, -4)], [(1, false, 0, false, 30, 34)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 148, [(512, -79), (544, -106), (520, -68), (552, -53), (568, -38), (532, -91), (540, -57), (554, 0), (529, -53), (561, -57), (533, -38)], [(2, true, 2, true, 157, -4), (2, true, 3, false, 209, -4), (3, false, 0, false, 149, -4), (1, true, 2, false, 145, -4)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 108, [(512, -68), (544, -72), (520, -68), (552, -53), (568, -34), (532, -72), (540, -72), (554, 0), (529, -34), (561, -19), (533, -19)], [(2, true, 2, true, 44, 15), (2, true, 3, false, 65, 15), (3, false, 0, false, 66, 15), (1, true, 2, false, 133, 15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 138, [(512, -82), (544, -87), (520, -68), (552, -53), (568, -49), (532, -102), (540, -91), (554, 0), (529, -45), (561, -34), (533, -49)], [(3, false, 0, false, 205, -11)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 166, [(512, -83), (544, -106), (520, -68), (552, -53), (568, -87), (532, -91), (540, -72), (554, 0), (529, -53), (561, -72), (533, -38)], [(1, false, 0, false, 67, -4)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 47, [(512, -53), (576, -76), (520, -53), (584, -57), (600, -19), (522, 0), (586, -4), (529, -19), (593, -23)], [(2, true, 3, false, 62, 15), (1, true, 2, false, 138, 15)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 89, [(512, -64), (520, -53), (536, -38), (522, 0), (529, -38)], [(2, true, 3, false, 110, -4), (1, true, 3, false, 128, -4)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 111, [(512, -71), (520, -53), (568, -23), (532, -75), (540, -38), (554, 0), (529, -42), (533, -27)], [(2, true, 2, true, 233, 7), (2, true, 3, false, 204, 7), (3, false, 0, false, 42, 7), (1, true, 2, false, 39, 7)]⟩))))
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 106, [(512, -68), (544, -110), (520, -53), (552, -57), (568, -72), (532, -95), (540, -76), (554, 0), (529, -38), (561, -76), (533, -42)], [(3, false, 0, false, 108, -4)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 127, [(512, -71), (544, -106), (520, -64), (552, -53), (568, -34), (532, -106), (540, -87), (554, 0), (529, -49), (561, -53), (533, -53)], [(3, false, 0, false, 101, -15)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 108, [(512, -83), (520, -53), (600, -53), (522, 0), (529, -53)], [(2, true, 3, false, 79, -19), (1, true, 2, false, 82, -19)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 187, [(512, -87), (520, -53), (568, -49), (532, -110), (540, -57), (554, 0), (529, -68), (533, -72)], [(3, false, 0, false, 74, -34), (1, false, 0, false, 68, -34)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 100, [(512, -83), (520, -53), (536, -53), (522, 0), (529, -53)], [(2, true, 3, false, 79, -19), (1, true, 3, false, 113, -19)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 113, [(512, -71), (520, -53), (536, -34), (650, 0), (529, -49)], [(2, true, 2, true, 206, -15), (2, true, 3, false, 36, -15), (3, false, 0, false, 197, -15), (1, true, 2, false, 189, -15)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 167, [(512, -98), (544, -106), (520, -68), (552, -53), (568, -68), (532, -121), (540, -72), (554, 0), (529, -68), (561, -72), (533, -72)], [(1, false, 0, false, 68, -34)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 78, [(512, -57), (520, -53), (568, -34), (532, -61), (540, -57), (554, 0), (529, -4), (533, -8)], [(2, true, 2, true, 213, 30), (2, true, 3, false, 214, 30), (3, false, 0, false, 215, 30), (1, true, 2, false, 212, 30)]⟩)))))))
    (Node0Trie.branch
      (Node0Trie.branch
        (Node0Trie.branch
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 0, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 203, [(522, 0), (529, -19)], [(2, true, 3, false, 10, 15), (1, true, 3, false, 9, 15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 126, [(512, -75), (576, -87), (520, -68), (584, -53), (600, -49), (522, -15), (586, 0), (529, -34), (593, -34)], [(2, true, 3, false, 62, 0), (1, true, 2, false, 61, 0)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 162, [(512, -98), (576, -106), (520, -68), (584, -53), (600, -53), (522, -15), (586, 0), (529, -68), (593, -72)], [(2, true, 3, false, 79, -34), (1, true, 2, false, 82, -34)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 86, [(512, -53), (520, -57), (568, 0), (532, -57), (540, -42), (554, -4), (529, -19), (533, -4)], [(2, true, 2, true, 40, 30), (2, true, 3, false, 41, 30), (3, false, 0, false, 42, 30), (1, true, 2, false, 39, 30)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 84, [(512, -68), (520, -53), (568, -72), (532, -76), (540, -57), (554, 0), (529, -19), (533, -23)], [(2, true, 2, true, 57, 15), (2, true, 3, false, 58, 15), (3, false, 0, false, 59, 15), (1, true, 2, false, 56, 15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 144, [(512, -94), (520, -53), (536, -68), (650, 0), (529, -68)], [(2, true, 2, true, 96, -34), (2, true, 3, false, 85, -34), (3, false, 0, false, 94, -34), (1, true, 2, false, 93, -34)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 83, [(512, -64), (520, -53), (568, -19), (532, -68), (540, -38), (554, 0), (529, -38), (533, -23)], [(2, true, 2, true, 40, 11), (2, true, 3, false, 41, 11), (3, false, 0, false, 130, 11), (1, true, 2, false, 132, 11)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 82, [(512, -68), (544, -110), (520, -53), (552, -57), (568, -53), (532, -76), (540, -76), (554, 0), (529, -19), (561, -57), (533, -23)], [(3, false, 0, false, 60, 15)]⟩))))
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 126, [(512, -53), (568, 0), (532, -76), (554, -19), (529, -19), (533, -23)], [(3, false, 0, false, 31, 15), (1, false, 0, false, 30, 15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 124, [(512, -75), (520, -53), (568, -53), (532, -95), (540, -57), (554, 0), (529, -38), (533, -42)], [(2, true, 2, true, 213, -4), (2, true, 3, false, 58, -4), (3, false, 0, false, 29, -4), (1, true, 2, false, 147, -4)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 25, [(512, -53), (520, -53), (568, 0), (532, -57), (540, -38), (554, 0), (529, -19), (533, -4)], [(2, true, 2, true, 40, 30), (2, true, 3, false, 41, 30), (3, false, 0, false, 42, 30), (1, true, 2, false, 39, 30)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 110, [(512, -64), (544, -87), (520, -68), (552, -53), (568, -30), (532, -87), (540, -72), (554, 0), (529, -30), (561, -34), (533, -34)], [(2, true, 2, true, 191, 4), (2, true, 3, false, 192, 4), (3, false, 0, false, 29, 4), (1, true, 2, false, 245, 4)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 130, [(512, -79), (544, -106), (520, -68), (552, -53), (568, -49), (532, -121), (540, -91), (554, 0), (529, -49), (561, -53), (533, -72)], [(3, false, 0, false, 101, -15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 119, [(512, -68), (544, -110), (520, -53), (552, -57), (568, -53), (532, -76), (540, -57), (554, 0), (529, -38), (561, -57), (533, -23)], [(2, true, 2, true, 49, 11), (2, true, 3, false, 50, 11), (3, false, 0, false, 163, 11), (1, true, 2, false, 48, 11)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 162, [(512, -79), (544, -87), (520, -68), (552, -53), (568, -49), (532, -102), (540, -72), (554, 0), (529, -49), (561, -34), (533, -53)], [(1, false, 0, false, 81, -15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 152, [(512, -82), (544, -106), (520, -68), (552, -53), (568, -34), (532, -87), (540, -72), (554, 0), (529, -49), (561, -53), (533, -34)], [(1, false, 0, false, 244, 0)]⟩)))))
        (Node0Trie.branch
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 203, [(520, -53), (568, -34), (540, -57), (554, 0)], [(3, false, 0, false, 16, -38), (1, false, 0, false, 15, -38)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 106, [(512, -68), (520, -53), (568, -34), (532, -72), (540, -38), (554, 0), (529, -38), (533, -23)], [(2, true, 2, true, 233, 11), (2, true, 3, false, 50, 11), (3, false, 0, false, 230, 11), (1, true, 2, false, 139, 11)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 24, [(512, -53), (520, -53), (536, -19), (522, 0), (529, -19)], [(2, true, 3, false, 107, 15), (1, true, 3, false, 38, 15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 156, [(512, -86), (544, -106), (520, -68), (552, -53), (568, -38), (532, -95), (540, -61), (554, 0), (529, -53), (561, -57), (533, -42)], [(1, false, 0, false, 203, -8)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 138, [(512, -83), (576, -106), (520, -68), (584, -53), (600, -87), (522, -15), (586, 0), (529, -34), (593, -72)], [(2, true, 3, false, 62, 0), (1, true, 2, false, 61, 0)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 131, [(512, -75), (544, -106), (520, -68), (552, -53), (568, -38), (532, -76), (540, -72), (554, 0), (529, -38), (561, -53), (533, -23)], [(1, false, 0, false, 67, 11)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 41, [(512, -53), (544, -76), (520, -53), (552, -57), (568, -19), (532, -95), (540, -76), (554, 0), (529, -19), (561, -23), (533, -42)], [(3, false, 0, false, 60, 15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 157, [(512, -82), (576, -87), (520, -68), (584, -53), (600, -49), (522, -15), (586, 0), (529, -45), (593, -34)], [(2, true, 3, false, 62, -11), (1, true, 2, false, 236, -11)]⟩))))
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 119, [(512, -68), (544, -110), (520, -53), (552, -57), (568, -72), (532, -76), (540, -57), (554, 0), (529, -38), (561, -76), (533, -23)], [(2, true, 2, true, 49, 11), (2, true, 3, false, 50, 11), (3, false, 0, false, 66, 11), (1, true, 2, false, 48, 11)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 126, [(512, -71), (520, -53), (536, -38), (650, 0), (529, -38)], [(2, true, 2, true, 148, -4), (2, true, 3, false, 91, -4), (3, false, 0, false, 92, -4), (1, true, 2, false, 34, -4)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 124, [(512, -83), (520, -53), (568, -53), (532, -106), (540, -57), (554, 0), (529, -53), (533, -57)], [(1, false, 0, false, 68, -19)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 68, [(512, -57), (520, -53), (600, -34), (522, 0), (529, -4)], [(2, true, 3, false, 220, 30), (1, true, 2, false, 219, 30)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 101, [(512, -83), (544, -110), (520, -53), (552, -57), (568, -53), (532, -125), (540, -76), (554, 0), (529, -53), (561, -57), (533, -76)], [(3, false, 0, false, 74, -19)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 108, [(512, -78), (520, -53), (568, -30), (532, -72), (540, -38), (554, 0), (529, -34), (533, -19)], [(2, true, 2, true, 124, 15), (2, true, 3, false, 65, 15), (3, false, 0, false, 66, 15), (1, true, 2, false, 177, 14)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 82, [(512, -68), (544, -110), (520, -53), (552, -57), (568, -53), (532, -57), (540, -57), (554, 0), (529, -19), (561, -57), (533, -4)], [(2, true, 2, true, 124, 30), (2, true, 3, false, 125, 30), (3, false, 0, false, 126, 30), (1, true, 2, false, 123, 30)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 169, [(512, -93), (544, -102), (520, -68), (552, -53), (568, -64), (532, -83), (540, -72), (554, 0), (529, -45), (561, -49), (533, -30)], [(2, true, 2, true, 64, 4), (2, true, 3, false, 65, 4), (3, false, 0, false, 66, 4), (1, true, 2, false, 63, 4)]⟩))))))
      (Node0Trie.branch
        (Node0Trie.branch
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 203, [(520, -53), (600, -53), (522, 0)], [(2, true, 3, false, 18, -19), (1, true, 2, false, 17, -19)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 60, [(512, -53), (520, -53), (600, -19), (522, 0), (529, -19)], [(2, true, 3, false, 62, 15), (1, true, 2, false, 138, 15)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 203, [(512, -94), (544, -106), (520, -68), (552, -53), (568, -68), (532, -110), (540, -72), (554, 0), (529, -68), (561, -72), (533, -57)], [(2, true, 2, true, 40, -23), (2, true, 3, false, 83, -23), (3, false, 0, false, 86, -23), (1, true, 2, false, 111, -23)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 171, [(512, -86), (520, -53), (568, -49), (532, -90), (540, -38), (554, 0), (529, -57), (533, -42)], [(2, true, 2, true, 184, -8), (2, true, 3, false, 204, -8), (3, false, 0, false, 135, -8), (1, true, 2, false, 210, -8)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 83, [(512, -68), (520, -53), (568, -53), (532, -76), (540, -57), (554, 0), (529, -19), (533, -23)], [(2, true, 2, true, 57, 15), (2, true, 3, false, 58, 15), (3, false, 0, false, 59, 15), (1, true, 2, false, 56, 15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 84, [(512, -68), (520, -53), (536, -42), (522, 0), (529, -23)], [(2, true, 3, false, 62, 11), (1, true, 3, false, 231, 11)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 48, [(512, -57), (520, -53), (568, -15), (532, -61), (540, -57), (554, 0), (529, -4), (533, -8)], [(3, false, 0, false, 104, 30), (1, false, 0, false, 103, 30)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 149, [(512, -79), (576, -87), (520, -68), (584, -53), (600, -49), (522, -15), (586, 0), (529, -49), (593, -34)], [(2, true, 3, false, 173, -15), (1, true, 2, false, 98, -15)]⟩))))
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 50, [(512, -34), (600, 0), (522, 0), (529, 0)], [(2, true, 3, false, 33, 34), (1, true, 2, false, 32, 34)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 113, [(512, -71), (520, -53), (568, -30), (532, -72), (540, -38), (554, 0), (529, -34), (533, -19)], [(2, true, 2, true, 124, 15), (2, true, 3, false, 65, 15), (3, false, 0, false, 248, 15), (1, true, 2, false, 177, 15)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 91, [(512, -64), (576, -87), (520, -64), (584, -53), (600, -15), (522, -11), (586, 0), (529, -30), (593, -34)], [(2, true, 3, false, 116, 4), (1, true, 2, false, 115, 4)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 187, [(512, -87), (544, -110), (520, -53), (552, -57), (568, -68), (532, -125), (540, -76), (554, 0), (529, -68), (561, -72), (533, -72)], [(3, false, 0, false, 74, -34)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 102, [(512, -64), (520, -53), (600, -34), (522, 0), (529, -34)], [(2, true, 3, false, 173, 0), (1, true, 2, false, 98, 0)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 168, [(512, -93), (544, -106), (520, -68), (552, -53), (568, -53), (532, -87), (540, -72), (554, 0), (529, -49), (561, -68), (533, -34)], [(2, true, 2, true, 124, 0), (2, true, 3, false, 65, 0), (3, false, 0, false, 66, 0), (1, true, 2, false, 187, 0)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 127, [(512, -71), (544, -106), (520, -64), (552, -53), (568, -34), (532, -87), (540, -68), (554, 0), (529, -49), (561, -53), (533, -34)], [(2, true, 2, true, 120, 0), (2, true, 3, false, 151, 0), (3, false, 0, false, 141, 0), (1, true, 2, false, 119, 0)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 203, [(512, -94), (544, -102), (520, -68), (552, -53), (568, -64), (532, -102), (540, -72), (554, 0), (529, -64), (561, -49), (533, -49)], [(2, true, 2, true, 164, -15), (2, true, 3, false, 165, -15), (3, false, 0, false, 174, -15), (1, true, 2, false, 179, -15)]⟩)))))
        (Node0Trie.branch
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 50, [(512, -34), (576, -57), (600, 0), (522, 0), (586, -4), (529, 0), (593, -4)], [(2, true, 3, false, 33, 34), (1, true, 2, false, 32, 34)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 127, [(512, -71), (576, -106), (520, -64), (584, -53), (600, -34), (522, -11), (586, 0), (529, -49), (593, -53)], [(2, true, 3, false, 110, -15), (1, true, 2, false, 247, -15)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 64, [(512, -53), (544, -76), (520, -53), (552, -57), (568, -19), (532, -76), (540, -57), (554, 0), (529, -19), (561, -23), (533, -23)], [(2, true, 2, true, 27, 15), (2, true, 3, false, 28, 15), (3, false, 0, false, 59, 15), (1, true, 2, false, 178, 15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 52, [(512, -56), (520, -53), (568, -23), (532, -61), (540, -57), (554, 0), (529, -4), (533, -8)], [(1, false, 0, false, 162, 30)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 203, [(512, -83), (576, -106), (520, -68), (584, -53), (600, -87), (522, -15), (586, 0), (529, -53), (593, -72)], [(2, true, 3, false, 62, -19), (1, true, 2, false, 55, -19)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 131, [(512, -75), (576, -106), (520, -68), (584, -53), (600, -38), (522, -15), (586, 0), (529, -38), (593, -53)], [(2, true, 3, false, 62, -4), (1, true, 2, false, 176, -4)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 66, [(512, -60), (520, -53), (568, -15), (532, -83), (540, -57), (554, 0), (529, -34), (533, -38)], [(3, false, 0, false, 99, 0), (1, false, 0, false, 144, 0)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 157, [(512, -82), (544, -87), (520, -68), (552, -53), (568, -49), (532, -83), (540, -72), (554, 0), (529, -45), (561, -34), (533, -30)], [(1, false, 0, false, 67, 4)]⟩))))
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 119, [(512, -68), (520, -53), (536, -72), (650, 0), (529, -38)], [(2, true, 2, true, 52, -4), (2, true, 3, false, 53, -4), (3, false, 0, false, 54, -4), (1, true, 2, false, 51, -4)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 60, [(512, -53), (520, -53), (568, -19), (532, -76), (540, -57), (554, 0), (529, -19), (533, -23)], [(1, false, 0, false, 143, 15)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 0, [(512, -38), (520, -53), (600, -4), (522, 0), (529, -4)], [(2, true, 3, false, 33, 30), (1, true, 2, false, 32, 30)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 110, [(512, -53), (544, -76), (520, -68), (552, -53), (568, -19), (532, -95), (540, -91), (554, 0), (529, -19), (561, -23), (533, -42)], [(3, false, 0, false, 60, 15)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 102, [(512, -83), (520, -53), (568, -34), (532, -106), (540, -57), (554, 0), (529, -53), (533, -57)], [(3, false, 0, false, 74, -19), (1, false, 0, false, 68, -19)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 163, [(512, -86), (544, -110), (520, -53), (552, -57), (568, -68), (532, -95), (540, -57), (554, 0), (529, -57), (561, -72), (533, -42)], [(2, true, 2, true, 184, -8), (2, true, 3, false, 50, -8), (3, false, 0, false, 149, -8), (1, true, 2, false, 210, -8)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 201, [(512, -98), (576, -106), (520, -68), (584, -53), (600, -68), (522, -15), (586, 0), (529, -68), (593, -72)], [(2, true, 3, false, 79, -34), (1, true, 2, false, 82, -34)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 82, [(512, -68), (544, -110), (520, -53), (552, -57), (568, -53), (532, -57), (540, -57), (554, 0), (529, -19), (561, -57), (533, -4)], [(1, false, 0, false, 255, 30)]⟩))))))))
  (Node0Trie.branch
    (Node0Trie.branch
      (Node0Trie.branch
        (Node0Trie.branch
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.branch
                  (Node0Trie.leaf ⟨{ stKm2 := 0, stKm1 := 2, tKm2Ex := false, reqNext2 := false }, 203, [(650, 0), (529, -19)], [(3, false, 0, false, 8, 15), (1, false, 0, false, 7, 15)]⟩)
                  (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 41, [(512, -53), (544, -76), (520, -53), (552, -57), (568, -4), (532, -61), (540, -57), (554, 0), (529, -19), (561, -23), (533, -8)], [(2, true, 2, true, 40, 26), (2, true, 3, false, 41, 26), (3, false, 0, false, 42, 26), (1, true, 2, false, 39, 26)]⟩))
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 119, [(512, -75), (544, -110), (520, -53), (552, -57), (568, -53), (532, -72), (540, -57), (554, 0), (529, -34), (561, -57), (533, -19)], [(2, true, 2, true, 64, 15), (2, true, 3, false, 65, 15), (3, false, 0, false, 66, 15), (1, true, 2, false, 123, 15)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 156, [(512, -98), (544, -106), (520, -68), (552, -53), (568, -53), (532, -129), (540, -91), (554, 0), (529, -68), (561, -72), (533, -76)], [(3, false, 0, false, 251, -34)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 163, [(512, -86), (576, -110), (520, -53), (584, -57), (600, -68), (522, 0), (586, -4), (529, -57), (593, -72)], [(2, true, 3, false, 195, -19), (1, true, 2, false, 194, -19)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 119, [(512, -68), (520, -53), (568, -53), (532, -91), (540, -57), (554, 0), (529, -38), (533, -42)], [(3, false, 0, false, 108, -4), (1, false, 0, false, 84, -4)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 88, [(512, -64), (544, -95), (520, -53), (552, -57), (568, -38), (532, -57), (540, -57), (554, 0), (529, -19), (561, -42), (533, -4)], [(1, false, 0, false, 162, 30)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 143, [(512, -79), (520, -53), (536, -53), (650, 0), (529, -53)], [(2, true, 2, true, 158, -19), (2, true, 3, false, 36, -19), (3, false, 0, false, 134, -19), (1, true, 2, false, 131, -19)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 82, [(512, -68), (576, -110), (520, -53), (584, -57), (600, -53), (522, 0), (586, -4), (529, -19), (593, -57)], [(2, true, 3, false, 62, 15), (1, true, 2, false, 61, 15)]⟩))))
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 126, [(512, -53), (568, 0), (532, -57), (554, -19), (529, -19), (533, -4)], [(2, true, 2, true, 40, 30), (2, true, 3, false, 41, 30), (3, false, 0, false, 42, 30), (1, true, 2, false, 39, 30)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 131, [(512, -75), (544, -91), (520, -68), (552, -53), (568, -34), (532, -76), (540, -72), (554, 0), (529, -38), (561, -38), (533, -23)], [(2, true, 2, true, 124, 11), (2, true, 3, false, 65, 11), (3, false, 0, false, 66, 11), (1, true, 2, false, 240, 11)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 85, [(512, -64), (520, -53), (536, -23), (650, 0), (529, -38)], [(2, true, 2, true, 221, -4), (2, true, 3, false, 36, -4), (3, false, 0, false, 218, -4), (1, true, 2, false, 211, -4)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 131, [(512, -75), (544, -106), (520, -68), (552, -53), (568, -38), (532, -95), (540, -91), (554, 0), (529, -38), (561, -53), (533, -42)], [(3, false, 0, false, 60, -4)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 149, [(512, -79), (544, -106), (520, -68), (552, -53), (568, -49), (532, -102), (540, -72), (554, 0), (529, -49), (561, -53), (533, -53)], [(1, false, 0, false, 81, -15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 157, [(512, -86), (544, -91), (520, -68), (552, -53), (568, -53), (532, -87), (540, -72), (554, 0), (529, -49), (561, -38), (533, -34)], [(2, true, 2, true, 202, 0), (2, true, 3, false, 65, 0), (3, false, 0, false, 196, 0), (1, true, 2, false, 179, 0)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 23, [(512, -53), (520, -53), (568, 0), (532, -76), (540, -57), (554, 0), (529, -19), (533, -23)], [(2, true, 2, true, 254, 15), (2, true, 3, false, 226, 15), (3, false, 0, false, 225, 15), (1, true, 2, false, 122, 15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 132, [(512, -75), (520, -53), (536, -34), (650, 0), (529, -49)], [(2, true, 2, true, 221, -15), (2, true, 3, false, 36, -15), (3, false, 0, false, 218, -15), (1, true, 2, false, 211, -15)]⟩)))))
        (Node0Trie.branch
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 203, [(520, -53), (568, -34), (540, -57), (554, 0)], [(2, true, 2, true, 25, -23), (2, true, 3, false, 13, -38), (3, false, 0, false, 14, -38), (1, true, 2, false, 24, -23)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 162, [(512, -79), (544, -87), (520, -68), (552, -53), (568, -49), (532, -102), (540, -72), (554, 0), (529, -49), (561, -34), (533, -53)], [(2, true, 2, true, 80, -15), (2, true, 3, false, 58, -15), (3, false, 0, false, 109, -15), (1, true, 2, false, 183, -15)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 166, [(512, -94), (576, -106), (520, -68), (584, -53), (600, -68), (522, -15), (586, 0), (529, -68), (593, -72)], [(2, true, 3, false, 79, -34), (1, true, 2, false, 82, -34)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 118, [(512, -78), (520, -53), (536, -49), (650, 0), (529, -30)], [(2, true, 2, true, 90, 4), (2, true, 3, false, 91, 4), (3, false, 0, false, 92, 4), (1, true, 2, false, 146, 3)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 109, [(512, -83), (544, -106), (520, -68), (552, -53), (568, -87), (532, -91), (540, -91), (554, 0), (529, -34), (561, -72), (533, -38)], [(3, false, 0, false, 60, 0)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 131, [(512, -75), (544, -106), (520, -68), (552, -53), (568, -38), (532, -76), (540, -72), (554, 0), (529, -38), (561, -53), (533, -23)], [(2, true, 2, true, 124, 11), (2, true, 3, false, 65, 11), (3, false, 0, false, 66, 11), (1, true, 2, false, 240, 11)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 106, [(512, -57), (520, -53), (568, -4), (532, -80), (540, -57), (554, 0), (529, -23), (533, -27)], [(3, false, 0, false, 99, 11), (1, false, 0, false, 88, 11)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 138, [(512, -79), (544, -87), (520, -68), (552, -53), (568, -49), (532, -87), (540, -72), (554, 0), (529, -49), (561, -34), (533, -34)], [(1, false, 0, false, 127, 0)]⟩))))
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 110, [(512, -49), (544, -72), (568, -15), (532, -53), (554, -15), (529, -15), (561, -19), (533, 0)], [(1, false, 0, false, 47, 34)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 106, [(512, -68), (544, -95), (520, -53), (552, -57), (568, -38), (532, -76), (540, -57), (554, 0), (529, -38), (561, -42), (533, -23)], [(2, true, 2, true, 237, 11), (2, true, 3, false, 50, 11), (3, false, 0, false, 163, 11), (1, true, 2, false, 167, 11)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 141, [(512, -83), (520, -53), (568, -53), (532, -106), (540, -57), (554, 0), (529, -53), (533, -57)], [(2, true, 2, true, 77, -19), (2, true, 3, false, 106, -19), (3, false, 0, false, 172, -19), (1, true, 2, false, 78, -19)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 110, [(512, -53), (520, -68), (568, 0), (532, -76), (540, -72), (554, -15), (529, -19), (533, -23)], [(3, false, 0, false, 31, 15), (1, false, 0, false, 30, 15)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 101, [(512, -83), (544, -110), (520, -53), (552, -57), (568, -53), (532, -106), (540, -57), (554, 0), (529, -53), (561, -57), (533, -57)], [(1, false, 0, false, 68, -19)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 148, [(512, -79), (576, -106), (520, -68), (584, -53), (600, -38), (522, -15), (586, 0), (529, -53), (593, -57)], [(2, true, 3, false, 110, -19), (1, true, 2, false, 247, -19)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 127, [(512, -71), (544, -106), (520, -64), (552, -53), (568, -34), (532, -87), (540, -68), (554, 0), (529, -49), (561, -53), (533, -34)], [(1, false, 0, false, 154, 0)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 83, [(512, -68), (520, -53), (568, -53), (532, -76), (540, -57), (554, 0), (529, -19), (533, -23)], [(2, true, 2, true, 57, 15), (2, true, 3, false, 58, 15), (3, false, 0, false, 59, 15), (1, true, 2, false, 56, 15)]⟩))))))
      (Node0Trie.branch
        (Node0Trie.branch
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 203, [(520, -53), (568, -53), (540, -76), (554, 0)], [(3, false, 0, false, 16, -38)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 167, [(512, -83), (544, -106), (520, -68), (552, -53), (568, -53), (532, -91), (540, -57), (554, 0), (529, -53), (561, -72), (533, -38)], [(2, true, 2, true, 49, -4), (2, true, 3, false, 50, -4), (3, false, 0, false, 163, -4), (1, true, 2, false, 187, -4)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 88, [(512, -64), (544, -95), (520, -53), (552, -57), (568, -38), (532, -57), (540, -57), (554, 0), (529, -19), (561, -42), (533, -4)], [(2, true, 2, true, 71, 30), (2, true, 3, false, 72, 30), (3, false, 0, false, 73, 30), (1, true, 2, false, 70, 30)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 52, [(512, -56), (520, -53), (600, -23), (522, 0), (529, -4)], [(2, true, 3, false, 199, 30), (1, true, 2, false, 198, 30)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 83, [(512, -68), (520, -53), (600, -72), (522, 0), (529, -19)], [(2, true, 3, false, 62, 15), (1, true, 2, false, 61, 15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 142, [(512, -79), (544, -106), (520, -68), (552, -53), (568, -38), (532, -110), (540, -76), (554, 0), (529, -53), (561, -57), (533, -57)], [(3, false, 0, false, 101, -19)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 65, [(512, -64), (520, -53), (536, -23), (522, 0), (529, -38)], [(2, true, 3, false, 102, -4), (1, true, 3, false, 207, -4)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 116, [(512, -79), (576, -102), (520, -64), (584, -53), (600, -30), (522, -11), (586, 0), (529, -34), (593, -49)], [(2, true, 3, false, 62, 0), (1, true, 2, false, 186, -1)]⟩))))
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 50, [(512, -34), (568, 0), (532, -76), (554, 0), (529, 0), (533, -23)], [(3, false, 0, false, 31, 34)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 130, [(512, -75), (576, -91), (520, -68), (584, -53), (600, -34), (522, -15), (586, 0), (529, -38), (593, -38)], [(2, true, 3, false, 62, -4), (1, true, 2, false, 150, -4)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 0, [(512, -38), (520, -53), (568, -4), (532, -80), (540, -76), (554, 0), (529, -4), (533, -27)], [(3, false, 0, false, 31, 30)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 107, [(512, -87), (544, -110), (520, -53), (552, -57), (568, -68), (532, -106), (540, -57), (554, 0), (529, -68), (561, -72), (533, -53)], [(1, false, 0, false, 68, -19)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 102, [(512, -64), (520, -53), (568, -34), (532, -106), (540, -76), (554, 0), (529, -34), (533, -57)], [(3, false, 0, false, 108, 0)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 109, [(512, -78), (576, -91), (520, -64), (584, -53), (600, -30), (522, -11), (586, 0), (529, -34), (593, -38)], [(2, true, 3, false, 62, 0), (1, true, 2, false, 186, 0)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 144, [(512, -75), (544, -106), (520, -68), (552, -53), (568, -49), (532, -91), (540, -72), (554, 0), (529, -49), (561, -53), (533, -38)], [(2, true, 2, true, 121, -4), (2, true, 3, false, 156, -4), (3, false, 0, false, 142, -4), (1, true, 2, false, 118, -4)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 125, [(512, -68), (544, -110), (520, -53), (552, -57), (568, -42), (532, -76), (540, -57), (554, 0), (529, -38), (561, -61), (533, -23)], [(2, true, 2, true, 49, 11), (2, true, 3, false, 50, 11), (3, false, 0, false, 163, 11), (1, true, 2, false, 48, 11)]⟩)))))
        (Node0Trie.branch
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 50, [(512, -34), (544, -57), (568, 0), (532, -76), (554, 0), (529, 0), (561, -4), (533, -23)], [(3, false, 0, false, 31, 34)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 126, [(512, -71), (576, -106), (520, -68), (584, -53), (600, -38), (522, -15), (586, 0), (529, -38), (593, -53)], [(2, true, 3, false, 62, -4), (1, true, 2, false, 138, -4)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 64, [(512, -53), (544, -76), (520, -53), (552, -57), (568, -19), (532, -76), (540, -57), (554, 0), (529, -19), (561, -23), (533, -23)], [(1, false, 0, false, 143, 15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 93, [(512, -71), (520, -53), (536, -27), (522, 0), (529, -42)], [(2, true, 3, false, 102, -8), (1, true, 3, false, 128, -8)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 152, [(512, -83), (544, -106), (520, -68), (552, -53), (568, -87), (532, -110), (540, -91), (554, 0), (529, -53), (561, -72), (533, -57)], [(3, false, 0, false, 101, -19)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 88, [(512, -64), (520, -53), (568, -19), (532, -87), (540, -57), (554, 0), (529, -38), (533, -42)], [(3, false, 0, false, 99, -4), (1, false, 0, false, 144, -4)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 101, [(512, -64), (576, -95), (520, -53), (584, -57), (600, -38), (522, 0), (586, -4), (529, -38), (593, -42)], [(2, true, 3, false, 110, -4), (1, true, 2, false, 98, -4)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 149, [(512, -79), (544, -106), (520, -68), (552, -53), (568, -49), (532, -91), (540, -72), (554, 0), (529, -49), (561, -53), (533, -38)], [(1, false, 0, false, 241, -4)]⟩))))
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 106, [(512, -68), (576, -110), (520, -53), (584, -57), (600, -72), (522, 0), (586, -4), (529, -38), (593, -76)], [(2, true, 3, false, 173, -4), (1, true, 2, false, 55, -4)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 110, [(512, -75), (544, -91), (520, -68), (552, -53), (568, -34), (532, -76), (540, -72), (554, 0), (529, -38), (561, -38), (533, -23)], [(1, false, 0, false, 67, 11)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 0, [(512, -38), (520, -53), (568, -4), (532, -61), (540, -57), (554, 0), (529, -4), (533, -8)], [(2, true, 2, true, 27, 30), (2, true, 3, false, 28, 30), (3, false, 0, false, 29, 30), (1, true, 2, false, 26, 30)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 68, [(512, -57), (520, -53), (568, -34), (532, -61), (540, -57), (554, 0), (529, -4), (533, -8)], [(1, false, 0, false, 162, 30)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 125, [(512, -83), (520, -53), (568, -34), (532, -87), (540, -38), (554, 0), (529, -53), (533, -38)], [(2, true, 2, true, 40, -4), (2, true, 3, false, 223, -4), (3, false, 0, false, 135, -4), (1, true, 2, false, 76, -4)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 52, [(512, -56), (520, -53), (568, -23), (532, -61), (540, -57), (554, 0), (529, -4), (533, -8)], [(2, true, 2, true, 191, 30), (2, true, 3, false, 192, 30), (3, false, 0, false, 193, 30), (1, true, 2, false, 190, 30)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 201, [(512, -98), (544, -106), (520, -68), (552, -53), (568, -68), (532, -140), (540, -91), (554, 0), (529, -68), (561, -72), (533, -91)], [(3, false, 0, false, 74, -34)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 144, [(512, -75), (544, -106), (520, -68), (552, -53), (568, -49), (532, -76), (540, -72), (554, 0), (529, -38), (561, -53), (533, -23)], [(2, true, 2, true, 64, 11), (2, true, 3, false, 65, 11), (3, false, 0, false, 66, 11), (1, true, 2, false, 63, 11)]⟩)))))))
    (Node0Trie.branch
      (Node0Trie.branch
        (Node0Trie.branch
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 203, [(520, -53), (568, -53), (540, -57), (554, 0)], [(2, true, 2, true, 12, -38), (2, true, 3, false, 13, -38), (3, false, 0, false, 14, -38), (1, true, 2, false, 11, -38)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 60, [(512, -53), (520, -53), (568, -19), (532, -76), (540, -57), (554, 0), (529, -19), (533, -23)], [(2, true, 2, true, 27, 15), (2, true, 3, false, 28, 15), (3, false, 0, false, 59, 15), (1, true, 2, false, 178, 15)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 137, [(512, -98), (520, -53), (536, -53), (650, 0), (529, -68)], [(2, true, 2, true, 96, -34), (2, true, 3, false, 85, -34), (3, false, 0, false, 94, -34), (1, true, 2, false, 93, -34)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 86, [(512, -53), (520, -57), (568, 0), (532, -76), (540, -61), (554, -4), (529, -19), (533, -23)], [(3, false, 0, false, 31, 15), (1, false, 0, false, 30, 15)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 185, [(512, -68), (520, -53), (568, -72), (532, -76), (540, -57), (554, 0), (529, -19), (533, -23)], [(1, false, 0, false, 67, 15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 149, [(512, -79), (576, -106), (520, -68), (584, -53), (600, -49), (522, -15), (586, 0), (529, -49), (593, -53)], [(2, true, 3, false, 173, -15), (1, true, 2, false, 98, -15)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 65, [(512, -68), (520, -53), (536, -53), (522, 0), (529, -19)], [(2, true, 3, false, 62, 15), (1, true, 3, false, 100, 15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 125, [(512, -75), (520, -53), (536, -38), (650, 0), (529, -38)], [(2, true, 2, true, 148, -4), (2, true, 3, false, 91, -4), (3, false, 0, false, 92, -4), (1, true, 2, false, 34, -4)]⟩))))
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 50, [(512, -34), (568, 0), (532, -57), (554, 0), (529, 0), (533, -4)], [(2, true, 2, true, 27, 34), (2, true, 3, false, 28, 34), (3, false, 0, false, 29, 34), (1, true, 2, false, 26, 34)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 107, [(512, -68), (544, -91), (520, -53), (552, -57), (568, -34), (532, -91), (540, -57), (554, 0), (529, -34), (561, -38), (533, -38)], [(2, true, 2, true, 27, 0), (2, true, 3, false, 28, 0), (3, false, 0, false, 29, 0), (1, true, 2, false, 153, 0)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 91, [(512, -64), (544, -87), (520, -64), (552, -53), (568, -15), (532, -91), (540, -87), (554, 0), (529, -30), (561, -34), (533, -38)], [(3, false, 0, false, 166, 4)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 68, [(512, -57), (520, -53), (568, -34), (532, -61), (540, -57), (554, 0), (529, -4), (533, -8)], [(2, true, 2, true, 213, 30), (2, true, 3, false, 214, 30), (3, false, 0, false, 215, 30), (1, true, 2, false, 212, 30)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 102, [(512, -64), (520, -53), (568, -34), (532, -87), (540, -57), (554, 0), (529, -34), (533, -38)], [(2, true, 2, true, 57, 0), (2, true, 3, false, 58, 0), (3, false, 0, false, 109, 0), (1, true, 2, false, 112, 0)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 142, [(512, -86), (544, -106), (520, -68), (552, -53), (568, -38), (532, -95), (540, -61), (554, 0), (529, -53), (561, -57), (533, -42)], [(2, true, 2, true, 40, -8), (2, true, 3, false, 41, -8), (3, false, 0, false, 181, -8), (1, true, 2, false, 180, -8)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 100, [(512, -68), (520, -53), (568, -34), (532, -61), (540, -38), (554, 0), (529, -23), (533, -8)], [(2, true, 2, true, 124, 26), (2, true, 3, false, 72, 26), (3, false, 0, false, 73, 26), (1, true, 2, false, 246, 26)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 116, [(512, -79), (544, -102), (520, -64), (552, -53), (568, -30), (532, -72), (540, -68), (554, 0), (529, -34), (561, -49), (533, -19)], [(2, true, 2, true, 124, 15), (2, true, 3, false, 72, 15), (3, false, 0, false, 66, 15), (1, true, 2, false, 182, 14)]⟩)))))
        (Node0Trie.branch
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 50, [(512, -34), (544, -57), (568, 0), (532, -57), (554, 0), (529, 0), (561, -4), (533, -4)], [(2, true, 2, true, 27, 34), (2, true, 3, false, 28, 34), (3, false, 0, false, 29, 34), (1, true, 2, false, 26, 34)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 149, [(512, -79), (544, -87), (520, -68), (552, -53), (568, -49), (532, -87), (540, -72), (554, 0), (529, -49), (561, -34), (533, -34)], [(2, true, 2, true, 164, 0), (2, true, 3, false, 165, 0), (3, false, 0, false, 185, 0), (1, true, 2, false, 140, 0)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 88, [(512, -64), (576, -95), (520, -53), (584, -57), (600, -38), (522, 0), (586, -4), (529, -19), (593, -42)], [(2, true, 3, false, 62, 15), (1, true, 2, false, 61, 15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 123, [(512, -78), (520, -53), (536, -30), (650, 0), (529, -34)], [(2, true, 2, true, 148, 0), (2, true, 3, false, 36, 0), (3, false, 0, false, 37, 0), (1, true, 2, false, 34, 0)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 203, [(512, -83), (544, -106), (520, -68), (552, -53), (568, -87), (532, -91), (540, -72), (554, 0), (529, -53), (561, -72), (533, -38)], [(2, true, 2, true, 49, -4), (2, true, 3, false, 50, -4), (3, false, 0, false, 66, -4), (1, true, 2, false, 48, -4)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 132, [(512, -75), (544, -106), (520, -64), (552, -53), (568, -34), (532, -87), (540, -68), (554, 0), (529, -49), (561, -53), (533, -34)], [(1, false, 0, false, 227, 0)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 78, [(512, -68), (520, -53), (568, -34), (532, -76), (540, -57), (554, 0), (529, -19), (533, -23)], [(3, false, 0, false, 60, 15), (1, false, 0, false, 67, 15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 110, [(512, -53), (576, -76), (520, -68), (584, -53), (600, -19), (522, -15), (586, 0), (529, -19), (593, -23)], [(2, true, 3, false, 33, 15), (1, true, 2, false, 32, 15)]⟩))))
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 106, [(512, -68), (544, -110), (520, -53), (552, -57), (568, -72), (532, -76), (540, -57), (554, 0), (529, -38), (561, -76), (533, -23)], [(1, false, 0, false, 97, 11)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 83, [(512, -60), (520, -53), (568, -19), (532, -83), (540, -57), (554, 0), (529, -38), (533, -42)], [(3, false, 0, false, 99, -4), (1, false, 0, false, 144, -4)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 108, [(512, -83), (520, -53), (568, -53), (532, -125), (540, -76), (554, 0), (529, -53), (533, -76)], [(3, false, 0, false, 74, -19)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 187, [(512, -87), (520, -53), (568, -49), (532, -91), (540, -38), (554, 0), (529, -68), (533, -53)], [(2, true, 2, true, 157, -19), (2, true, 3, false, 222, -19), (3, false, 0, false, 135, -19), (1, true, 2, false, 76, -19)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 110, [(512, -83), (576, -110), (520, -53), (584, -57), (600, -53), (522, 0), (586, -4), (529, -53), (593, -57)], [(2, true, 3, false, 79, -19), (1, true, 2, false, 82, -19)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 149, [(512, -87), (544, -106), (520, -68), (552, -53), (568, -38), (532, -95), (540, -72), (554, 0), (529, -53), (561, -57), (533, -42)], [(2, true, 2, true, 40, -8), (2, true, 3, false, 41, -8), (3, false, 0, false, 229, -8), (1, true, 2, false, 243, -8)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 178, [(512, -98), (544, -106), (520, -68), (552, -53), (568, -68), (532, -121), (540, -72), (554, 0), (529, -68), (561, -72), (533, -72)], [(2, true, 2, true, 256, -34), (2, true, 3, false, 106, -34), (3, false, 0, false, 136, -34), (1, true, 2, false, 257, -34)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 19, [(512, -53), (520, -53), (536, -4), (522, 0), (529, -19)], [(2, true, 3, false, 107, 15), (1, true, 3, false, 252, 15)]⟩))))))
      (Node0Trie.branch
        (Node0Trie.branch
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 203, [(520, -53), (536, -53), (650, 0)], [(2, true, 2, true, 20, -38), (2, true, 3, false, 21, -38), (3, false, 0, false, 22, -38), (1, true, 2, false, 19, -38)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 108, [(512, -68), (576, -72), (520, -68), (584, -53), (600, -34), (522, -15), (586, 0), (529, -34), (593, -19)], [(2, true, 3, false, 62, 0), (1, true, 2, false, 138, 0)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 203, [(512, -94), (544, -106), (520, -68), (552, -53), (568, -68), (532, -110), (540, -72), (554, 0), (529, -68), (561, -72), (533, -57)], [(1, false, 0, false, 81, -23)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 171, [(512, -86), (520, -53), (568, -49), (532, -109), (540, -57), (554, 0), (529, -57), (533, -61)], [(3, false, 0, false, 74, -23), (1, false, 0, false, 68, -23)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 138, [(512, -83), (544, -106), (520, -68), (552, -53), (568, -87), (532, -72), (540, -72), (554, 0), (529, -34), (561, -72), (533, -19)], [(2, true, 2, true, 64, 15), (2, true, 3, false, 65, 15), (3, false, 0, false, 66, 15), (1, true, 2, false, 63, 15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 149, [(512, -79), (544, -106), (520, -68), (552, -53), (568, -49), (532, -91), (540, -72), (554, 0), (529, -49), (561, -53), (533, -38)], [(2, true, 2, true, 171, -4), (2, true, 3, false, 208, -4), (3, false, 0, false, 175, -4), (1, true, 2, false, 168, -4)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 167, [(512, -87), (520, -53), (536, -68), (650, 0), (529, -49)], [(2, true, 2, true, 52, -15), (2, true, 3, false, 53, -15), (3, false, 0, false, 54, -15), (1, true, 2, false, 51, -15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 127, [(512, -79), (520, -53), (568, -30), (532, -95), (540, -57), (554, 0), (529, -38), (533, -42)], [(2, true, 2, true, 27, -4), (2, true, 3, false, 28, -4), (3, false, 0, false, 59, -4), (1, true, 2, false, 153, -4)]⟩))))
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 126, [(512, -53), (568, 0), (532, -76), (554, -19), (529, -19), (533, -23)], [(2, true, 2, true, 27, 15), (2, true, 3, false, 28, 15), (3, false, 0, false, 29, 15), (1, true, 2, false, 26, 15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 126, [(512, -71), (544, -106), (520, -68), (552, -53), (568, -38), (532, -95), (540, -91), (554, 0), (529, -38), (561, -53), (533, -42)], [(3, false, 0, false, 60, -4)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 84, [(512, -64), (520, -53), (568, -38), (532, -76), (540, -57), (554, 0), (529, -19), (533, -23)], [(1, false, 0, false, 97, 15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 187, [(512, -87), (576, -110), (520, -53), (584, -57), (600, -68), (522, 0), (586, -4), (529, -68), (593, -72)], [(2, true, 3, false, 217, -19), (1, true, 2, false, 216, -19)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 89, [(512, -64), (520, -53), (568, -15), (532, -87), (540, -57), (554, 0), (529, -34), (533, -38)], [(2, true, 2, true, 161, 0), (2, true, 3, false, 160, 0), (3, false, 0, false, 75, 0), (1, true, 2, false, 69, 0)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 101, [(512, -64), (544, -95), (520, -53), (552, -57), (568, -23), (532, -76), (540, -57), (554, 0), (529, -38), (561, -42), (533, -23)], [(2, true, 2, true, 184, 11), (2, true, 3, false, 50, 11), (3, false, 0, false, 152, 11), (1, true, 2, false, 253, 11)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 126, [(512, -71), (544, -106), (520, -68), (552, -53), (568, -38), (532, -76), (540, -72), (554, 0), (529, -38), (561, -53), (533, -23)], [(2, true, 2, true, 124, 11), (2, true, 3, false, 65, 11), (3, false, 0, false, 66, 11), (1, true, 2, false, 240, 11)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 66, [(512, -67), (520, -53), (568, -15), (532, -61), (540, -38), (554, 0), (529, -23), (533, -8)], [(2, true, 2, true, 124, 26), (2, true, 3, false, 72, 26), (3, false, 0, false, 73, 26), (1, true, 2, false, 250, 26)]⟩)))))
        (Node0Trie.branch
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 50, [(512, -34), (536, 0), (650, 0), (529, 0)], [(2, true, 2, true, 35, 34), (2, true, 3, false, 36, 34), (3, false, 0, false, 37, 34), (1, true, 2, false, 34, 34)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 119, [(512, -68), (520, -53), (536, -53), (650, 0), (529, -38)], [(2, true, 2, true, 52, -4), (2, true, 3, false, 53, -4), (3, false, 0, false, 54, -4), (1, true, 2, false, 51, -4)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 23, [(512, -53), (520, -53), (568, 0), (532, -76), (540, -57), (554, 0), (529, -19), (533, -23)], [(3, false, 0, false, 99, 15), (1, false, 0, false, 88, 15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 3, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 48, [(512, -57), (520, -53), (568, -15), (532, -61), (540, -57), (554, 0), (529, -4), (533, -8)], [(2, true, 2, true, 191, 29), (2, true, 3, false, 192, 29), (3, false, 0, false, 193, 29), (1, true, 2, false, 190, 29)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 203, [(512, -83), (520, -53), (536, -87), (650, 0), (529, -53)], [(2, true, 2, true, 52, -19), (2, true, 3, false, 53, -19), (3, false, 0, false, 54, -19), (1, true, 2, false, 51, -19)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 132, [(512, -75), (576, -106), (520, -64), (584, -53), (600, -34), (522, -11), (586, 0), (529, -49), (593, -53)], [(2, true, 3, false, 110, -15), (1, true, 2, false, 247, -15)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 91, [(512, -64), (544, -87), (520, -64), (552, -53), (568, -15), (532, -72), (540, -68), (554, 0), (529, -30), (561, -34), (533, -19)], [(2, true, 2, true, 40, 15), (2, true, 3, false, 41, 15), (3, false, 0, false, 42, 15), (1, true, 2, false, 39, 15)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 91, [(512, -64), (520, -53), (568, -38), (532, -76), (540, -57), (554, 0), (529, -19), (533, -23)], [(2, true, 2, true, 57, 15), (2, true, 3, false, 58, 15), (3, false, 0, false, 59, 15), (1, true, 2, false, 56, 15)]⟩))))
          (Node0Trie.branch
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 3, tKm2Ex := false, reqNext2 := false }, 119, [(512, -68), (520, -53), (536, -72), (522, 0), (529, -38)], [(2, true, 3, false, 62, -4), (1, true, 3, false, 55, -4)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 47, [(512, -53), (544, -76), (520, -53), (552, -57), (568, -19), (532, -57), (540, -57), (554, 0), (529, -19), (561, -23), (533, -4)], [(1, false, 0, false, 162, 30)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 101, [(512, -64), (520, -53), (536, -38), (650, 0), (529, -38)], [(2, true, 2, true, 87, -4), (2, true, 3, false, 36, -4), (3, false, 0, false, 37, -4), (1, true, 2, false, 34, -4)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := false }, 108, [(512, -68), (544, -72), (520, -68), (552, -53), (568, -34), (532, -91), (540, -91), (554, 0), (529, -34), (561, -19), (533, -38)], [(3, false, 0, false, 60, 0)]⟩)))
            (Node0Trie.branch
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 1, tKm2Ex := true, reqNext2 := false }, 184, [(512, -98), (544, -106), (520, -68), (552, -53), (568, -53), (532, -110), (540, -72), (554, 0), (529, -68), (561, -72), (533, -57)], [(2, true, 2, true, 40, -23), (2, true, 3, false, 83, -23), (3, false, 0, false, 86, -23), (1, true, 2, false, 111, -23)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 1, stKm1 := 2, tKm2Ex := true, reqNext2 := true }, 125, [(512, -86), (544, -110), (520, -53), (552, -57), (568, -68), (532, -95), (540, -57), (554, 0), (529, -57), (561, -72), (533, -42)], [(1, false, 0, false, 84, -8)]⟩))
              (Node0Trie.branch
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 137, [(512, -82), (520, -53), (536, -49), (650, 0), (529, -53)], [(2, true, 2, true, 158, -19), (2, true, 3, false, 36, -19), (3, false, 0, false, 134, -19), (1, true, 2, false, 131, -19)]⟩)
                (Node0Trie.leaf ⟨{ stKm2 := 2, stKm1 := 1, tKm2Ex := false, reqNext2 := false }, 201, [(512, -98), (520, -53), (536, -68), (650, 0), (529, -68)], [(2, true, 2, true, 96, -34), (2, true, 3, false, 85, -34), (3, false, 0, false, 94, -34), (1, true, 2, false, 93, -34)]⟩)))))))))

/-- Exact list of all legal `0`-defect column transitions `(stK, tEx, te, rn2)` out of `rk`. -/
def legalTrans0 (rk : RunKey0) : List (Nat × Bool × Nat × Bool) :=
  ([1, 2, 3] : List Nat).flatMap fun stK =>
    if stK == 2 && !(rk.stKm1 == 1 || rk.stKm1 == 3) then []
    else if rk.stKm1 == 3 && !(stK == 1 || stK == 2) then []
    else if rk.reqNext2 && stK != 1 then []
    else if !rk.reqNext2 && rk.stKm2 == 1 && rk.stKm1 == 2 && stK == 1 then []
    else if rk.stKm1 == 1 && stK == 1 then [(1, true, 2, false)]
    else if rk.stKm1 == 3 && stK == 1 then [(1, true, if rk.stKm2 == 1 then 2 else 3, false)]
    else if rk.stKm1 == 1 && stK == 2 then [(2, true, 2, true), (2, true, 3, false)]
    else if rk.stKm1 == 3 && stK == 2 then [(2, true, 3, false)]
    else [(stK, false, 0, false)]

/-- Initial `ne = 1` open-left `DP10` table at column 1 (`st1 ∈ {1="2", 2="1L", 3="1R"}`). -/
def initDP0 (st1 : Nat) : DP10 :=
  [ ({ xp := true, xq := false, xt := false, cp := false, cq := true, ct := false,
       cs := false, cr := false, crPre := false, ne := true }, W_S + 2 * W_N),
    ({ xp := false, xq := true, xt := false, cp := true, cq := false, ct := false,
       cs := false, cr := hasL st1, crPre := false, ne := true }, W_S + W_N) ]

/-- Check one vertex `u < numNodes`: open-close potential bound, edge completeness, + all `stepCol0` edges. -/
def checkNode (u : Nat) : Bool :=
  match nodeTrie.get u with
  | none => false
  | some nd =>
    let dpU := unpackDP10 nd.dp
    let oc := DP10.openCloseScore (hasR nd.rk.stKm2) (hasR nd.rk.stKm1) (hasL nd.rk.stKm1) nd.rk.tKm2Ex dpU
    let okOc := decide (0 ≤ nd.pot) && decide (NEG / 2 < oc) && decide (-202 ≤ nd.pot + 4 * oc)
    let okComp := (legalTrans0 nd.rk).all (fun tr =>
      nd.edges.any (fun e => (e.1, e.2.1, e.2.2.1, e.2.2.2.1) == tr))
    let okEds := nd.edges.all (fun e =>
      let (stK, tEx, te, rn2, v, c) := e
      decide (v < numNodes) &&
      match nodeTrie.get v with
      | none => false
      | some ndV =>
        let rkExp : RunKey0 := { stKm2 := nd.rk.stKm1, stKm1 := stK, tKm2Ex := tEx, reqNext2 := rn2 }
        (ndV.rk == rkExp) &&
        decide (ndV.pot ≤ nd.pot + 4 * c - 1) &&
        DP10.leShiftBool c (unpackDP10 ndV.dp) (stepCol0 nd.rk stK tEx te dpU))
    okOc && okComp && okEds

/-- Check initial states `u = 0, 1, 2` match `st1 = 1, 2, 3` with `c0 = 34` and `lhs0 ≤ 4*c0 - pot`. -/
def checkInit (u st1 : Nat) : Bool :=
  match nodeTrie.get u with
  | none => false
  | some nd =>
    (nd.rk == { stKm2 := 0, stKm1 := st1, tKm2Ex := false, reqNext2 := false }) &&
    decide (-67 ≤ 4 * 34 - nd.pot) &&
    DP10.leShiftBool 34 (unpackDP10 nd.dp) (initDP0 st1)

theorem cert0Def_init_ok : checkInit 0 1 && checkInit 1 2 && checkInit 2 3 = true := by rfl

def checkRange (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => checkNode lo && checkRange (lo + 1) n

theorem checkRange_sound {lo n : Nat} (h : checkRange lo n = true) :
    ∀ i < n, checkNode (lo + i) = true := by
  induction n generalizing lo with
  | zero => intro i hi; omega
  | succ n' ih =>
    intro i hi
    dsimp only [checkRange] at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i' =>
      have h1 := ih h.2 i' (by omega)
      simpa [show lo + 1 + i' = lo + (i' + 1) by omega] using h1

theorem cert0Def_batch_0 : checkRange 0 33 = true := by rfl
theorem cert0Def_batch_1 : checkRange 33 33 = true := by rfl
theorem cert0Def_batch_2 : checkRange 66 33 = true := by rfl
theorem cert0Def_batch_3 : checkRange 99 33 = true := by rfl
theorem cert0Def_batch_4 : checkRange 132 33 = true := by rfl
theorem cert0Def_batch_5 : checkRange 165 33 = true := by rfl
theorem cert0Def_batch_6 : checkRange 198 33 = true := by rfl
theorem cert0Def_batch_7 : checkRange 231 27 = true := by rfl

theorem cert0Def_all_nodes : ∀ u < numNodes, checkNode u = true := by
  intro u hu
  dsimp only [numNodes] at hu
  by_cases h0 : u < 33
  · have h := checkRange_sound cert0Def_batch_0 (u - 0) (by omega)
    simpa [show 0 + (u - 0) = u by omega] using h
  by_cases h1 : u < 66
  · have h := checkRange_sound cert0Def_batch_1 (u - 33) (by omega)
    simpa [show 33 + (u - 33) = u by omega] using h
  by_cases h2 : u < 99
  · have h := checkRange_sound cert0Def_batch_2 (u - 66) (by omega)
    simpa [show 66 + (u - 66) = u by omega] using h
  by_cases h3 : u < 132
  · have h := checkRange_sound cert0Def_batch_3 (u - 99) (by omega)
    simpa [show 99 + (u - 99) = u by omega] using h
  by_cases h4 : u < 165
  · have h := checkRange_sound cert0Def_batch_4 (u - 132) (by omega)
    simpa [show 132 + (u - 132) = u by omega] using h
  by_cases h5 : u < 198
  · have h := checkRange_sound cert0Def_batch_5 (u - 165) (by omega)
    simpa [show 165 + (u - 165) = u by omega] using h
  by_cases h6 : u < 231
  · have h := checkRange_sound cert0Def_batch_6 (u - 198) (by omega)
    simpa [show 198 + (u - 198) = u by omega] using h
  by_cases h7 : u < 258
  · have h := checkRange_sound cert0Def_batch_7 (u - 231) (by omega)
    simpa [show 231 + (u - 231) = u by omega] using h
  omega

private lemma soundDP10_of_leShift_init {M : Erdos1066.Lower19_72.OuterModel.MinimalCounterexample19_72}
    {F : RunFrontier M} {dp1 dp2 : DP10} {c : Int}
    (h2 : SoundDP10 F dp2) (hcheck : DP10.leShiftBool c dp1 dp2 = true) :
    SoundDP10 F (DP10.shift c dp1) := by
  intro p hp _
  obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hp
  have hall := List.all_eq_true.mp hcheck kv hkv
  obtain ⟨kv2, hkv2, hcond⟩ := List.any_eq_true.mp hall
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq] at hcond
  obtain ⟨⟨hk, hgt⟩, hle⟩ := hcond
  have hNEG : NEG = -1000000 := rfl
  have hr := h2 kv2 hkv2 (by omega)
  rw [hk] at hr
  exact RunFrontier.Realizes.mono hle hr

/-- **Master Pure-Kernel Infinite `0`-Defect Run Exclusion (`cert0Def_chain_contradiction`):**
Any sequence of `L ≥ 269` legal `0`-defect `RunColStep` transitions starting from `initDP0 st1`
on a `MinimalCounterexample19_72` derives `False`! -/
theorem cert0Def_chain_contradiction {M : Erdos1066.Lower19_72.OuterModel.MinimalCounterexample19_72}
    (L : Nat) (hL : certLBound ≤ L)
    (st1 : Nat) (hst1 : st1 = 1 ∨ st1 = 2 ∨ st1 = 3)
    (F : Nat → RunFrontier M) (rk : Nat → RunKey0)
    (hrk0 : rk 0 = { stKm2 := 0, stKm1 := st1, tKm2Ex := false, reqNext2 := false })
    (hinit : SoundDP10 (F 0) (initDP0 st1))
    (tr : Nat → Nat × Bool × Nat × Bool)
    (hstep : ∀ k < L,
      tr k ∈ legalTrans0 (rk k) ∧
      rk (k + 1) = { stKm2 := (rk k).stKm1, stKm1 := (tr k).1, tKm2Ex := (tr k).2.1, reqNext2 := (tr k).2.2.2 } ∧
      ∃ S : RunColStep (F k) false (rk k).tKm2Ex (tr k).2.1 false false
              (hasR (rk k).stKm2 && !(rk k).tKm2Ex)
              (hasR (rk k).stKm1 && !(tr k).2.1)
              (hasL (rk k).stKm1 && !(rk k).tKm2Ex)
              (hasL (tr k).1 && !(tr k).2.1)
              false (tr k).2.2.1 0,
        S.nextFrontier = F (k + 1))
    (E_p E_q E_t : Finset Erdos1066.Plane)
    (hEp_card : E_p.card ≤ 1)
    (hEq_card : E_q.card ≤ if hasR (rk L).stKm1 then 3 else 2)
    (hEt_card : E_t.card ≤ 1)
    (hEp_only : ∀ v ∈ E_p, ∀ x ∈ (F L).proc, dist x v = 1 → x = (F L).pPrev)
    (hEq_only : ∀ v ∈ E_q, ∀ x ∈ (F L).proc, dist x v = 1 → x = (F L).qPrev)
    (hEt_only : ∀ v ∈ E_t, ∀ x ∈ (F L).proc, dist x v = 1 → (F L).tPrev = some x)
    (ht_eq : (F L).tPrev.isSome = (rk L).tKm2Ex)
    (hs_imp : (F L).sPrev.isSome = true → (hasR (rk L).stKm2 && !(rk L).tKm2Ex) = true)
    (hr_imp : (F L).rCur.isSome = true → (hasL (rk L).stKm1 && !(rk L).tKm2Ex) = true)
    (hcov : ∀ x ∈ (F L).proc, Erdos1066.Lower5_19.unitNbs M.X x ⊆
      (F L).charged ∪ {(F L).pPrev, (F L).qPrev} ∪ optSet (F L).tPrev ∪ optSet (F L).sPrev ∪ optSet (F L).rCur ∪
      E_p ∪ E_q ∪ E_t) : False := by
  -- Unpack initial vertex u0 ∈ {0, 1, 2} matching st1:
  have hinit_all := cert0Def_init_ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at hinit_all
  have h0 : ∃ u0 < numNodes, ∃ nd0, nodeTrie.get u0 = some nd0 ∧ nd0.rk = rk 0 ∧
      -67 ≤ 4 * 34 - nd0.pot ∧ SoundDP10 (F 0) (DP10.shift 34 (unpackDP10 nd0.dp)) := by
    rcases hst1 with rfl | rfl | rfl
    · have hci := hinit_all.1.1; dsimp only [checkInit] at hci
      cases hg : nodeTrie.get 0 with
      | none => simp [hg] at hci
      | some nd0 =>
        simp only [hg, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hci
        exact ⟨0, by decide, nd0, hg, by rw [hrk0, hci.1.1], hci.1.2, soundDP10_of_leShift_init hinit hci.2⟩
    · have hci := hinit_all.1.2; dsimp only [checkInit] at hci
      cases hg : nodeTrie.get 1 with
      | none => simp [hg] at hci
      | some nd0 =>
        simp only [hg, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hci
        exact ⟨1, by decide, nd0, hg, by rw [hrk0, hci.1.1], hci.1.2, soundDP10_of_leShift_init hinit hci.2⟩
    · have hci := hinit_all.2; dsimp only [checkInit] at hci
      cases hg : nodeTrie.get 2 with
      | none => simp [hg] at hci
      | some nd0 =>
        simp only [hg, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hci
        exact ⟨2, by decide, nd0, hg, by rw [hrk0, hci.1.1], hci.1.2, soundDP10_of_leShift_init hinit hci.2⟩
  -- Induct along k = 0..L maintaining (u, nd, c) with 4*c >= k + lhs0 + nd.pot and SoundDP10 (F k) (shift c dp):
  have hind : ∀ k ≤ L, ∃ u < numNodes, ∃ nd, ∃ c : Int,
      nodeTrie.get u = some nd ∧ nd.rk = rk k ∧ (k : Int) + -67 + nd.pot ≤ 4 * c ∧
      SoundDP10 (F k) (DP10.shift c (unpackDP10 nd.dp)) := by
    intro k
    induction k with
    | zero =>
      intro _; obtain ⟨u0, hu0, nd0, hg0, hrk, hpot, hs0⟩ := h0
      exact ⟨u0, hu0, nd0, 34, hg0, hrk, by omega, hs0⟩
    | succ k' ih =>
      intro hkL
      obtain ⟨u, hu, nd, c, hgu, hrku, hpot, hsu⟩ := ih (by omega)
      obtain ⟨htr_mem, hrk_next, S, hS_eq⟩ := hstep k' (by omega)
      have hcn := cert0Def_all_nodes u hu
      dsimp only [checkNode] at hcn
      rw [hgu] at hcn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcn
      obtain ⟨⟨⟨⟨hpot_nn, _⟩, _⟩, hcomp⟩, heds⟩ := hcn
      rw [← hrku] at htr_mem
      have hfind := List.all_eq_true.mp hcomp (tr k') htr_mem
      obtain ⟨e, he_mem, he_eq⟩ := List.any_eq_true.mp hfind
      have he_ok := List.all_eq_true.mp heds e he_mem
      rcases e with ⟨stK, tEx, te, rn2, v, g⟩
      have htr_eq : (stK, tEx, te, rn2) = tr k' := eq_of_beq he_eq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he_ok
      obtain ⟨hv_lt, he_rest⟩ := he_ok
      cases hgv : nodeTrie.get v with
      | none => simp [hgv] at he_rest
      | some ndV =>
        simp only [hgv, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he_rest
        obtain ⟨⟨hrkV, hpotV⟩, hle_shift⟩ := he_rest
        refine ⟨v, hv_lt, ndV, c + g, hgv, ?_, by push_cast; omega, ?_⟩
        · rw [hrkV, hrk_next, hrku, ← htr_eq]
        · have htr1 : (tr k').1 = stK := (congrArg Prod.fst htr_eq).symm
          have htr2 : (tr k').2.1 = tEx := (congrArg (fun x => x.2.1) htr_eq).symm
          have htr3 : (tr k').2.2.1 = te := (congrArg (fun x => x.2.2.1) htr_eq).symm
          rw [← hS_eq]
          have hle_shift' : DP10.leShiftBool g (unpackDP10 ndV.dp)
              (DP10.stepCol false (rk k').tKm2Ex (tr k').2.1 false false
                (hasR (rk k').stKm2 && !(rk k').tKm2Ex) (hasR (rk k').stKm1 && !(tr k').2.1)
                (hasL (rk k').stKm1 && !(rk k').tKm2Ex) (hasL (tr k').1 && !(tr k').2.1)
                false (tr k').2.2.1 0 (unpackDP10 nd.dp)) = true := by
            rw [← hrku, htr1, htr2, htr3]; exact hle_shift
          exact SoundDP10.stepCol_of_leShift S (by omega) hsu hle_shift'
  -- At k = L, derive contradiction from openCloseScore:
  obtain ⟨uL, huL, ndL, cL, hguL, hrkL, hpotL, hsL⟩ := hind L (le_refl _)
  have hcnL := cert0Def_all_nodes uL huL
  dsimp only [checkNode] at hcnL; rw [hguL] at hcnL
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcnL
  obtain ⟨⟨⟨⟨hpotL_nn, hoc_gt⟩, hoc_pot⟩, _⟩, _⟩ := hcnL
  have hcL_ge : -100000 ≤ cL := by omega
  have hsh := DP10.openCloseScore_shift_ge (hasR ndL.rk.stKm2) (hasR ndL.rk.stKm1) (hasL ndL.rk.stKm1)
    ndL.rk.tKm2Ex (unpackDP10 ndL.dp) cL hcL_ge hoc_gt
  have hge0 : 0 ≤ DP10.openCloseScore (hasR ndL.rk.stKm2) (hasR ndL.rk.stKm1) (hasL ndL.rk.stKm1)
      ndL.rk.tKm2Ex (DP10.shift cL (unpackDP10 ndL.dp)) := by
    dsimp only [certLBound] at hL; omega
  rw [hrkL] at hge0
  exact SoundDP10.openClose_contradiction E_p E_q E_t hEp_card hEq_card hEt_card
    hEp_only hEq_only hEt_only ht_eq hs_imp hr_imp hcov hsL hge0

end Erdos1066.Lower19_72.Cert0Def
