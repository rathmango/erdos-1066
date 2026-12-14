module

public import Erdos1066.Lower19_72_R32Sim
public import Erdos1066.Lower19_72_R32Results

@[expose] public section

open G3bRoute Erdos1066.Lower19_72
set_option autoImplicit false
open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.ConeChord
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10 RunFrontier SoundDP10 RunColStep insOpt insOpt_subset notMem_insOpt)
open Erdos1066.Lower19_72.DPM1
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13
open Erdos1066.Lower19_72.CertRuleBase
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterChordBridge
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterWindowChord
open Erdos1066.Lower19_72.OuterStepBridge
open Erdos1066.Lower19_72.OuterRunBridge
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterIntervalDP
open Erdos1066.Lower19_72.OuterPreSwap
open Erdos1066.Lower19_72.OuterPrefixDAG
open Erdos1066.Lower19_72.OuterCertVerifier
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.OuterChordApply
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterWindowRefute
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSteps
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterStripExec
open Erdos1066.Lower19_72.OuterStripRun
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterCrossJunc
open Erdos1066.Lower19_72.OuterLawA
open Erdos1066.Lower19_72.OuterM1Credits
open Erdos1066.Lower19_72.OuterClassifyBase
open Erdos1066.Lower19_72.OuterClassifyFine
open Erdos1066.Lower19_72.OuterDispatch
open Erdos1066.Lower19_72.OuterCleanV10
open Erdos1066.Lower19_72.OuterGeomDischarge
open Erdos1066.Lower19_72.OuterIntraSep
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exact
open Erdos1066.Lower19_72.OuterV10Traj
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterV10ExecRun
open Erdos1066.Lower19_72.OuterV10Corners
open Erdos1066.Lower19_72.OuterV10CornerCompose
open Erdos1066.Lower19_72.OuterWinInv3
open Erdos1066.Lower19_72.OuterV10ExecWin
open Erdos1066.Lower19_72.OuterV10SubExec
open Erdos1066.Lower19_72.OuterV10SubExec2
open Erdos1066.Lower19_72.OuterClassifyGeom hiding effectiveFirst effectiveLast EndKind
open Erdos1066.Lower19_72.OuterMidCorner
open Erdos1066.Lower19_72.OuterMntiExec
open Erdos1066.Lower19_72.OuterS3Exec
open Erdos1066.Lower19_72.CertData
open Erdos1066.Lower19_72.CertRule
open Erdos1066.Lower19_72.OuterNodeSpec
open Erdos1066.Lower19_72.CertRuleTails
open Erdos1066.Lower19_72.OuterRuleSound
open G3b R30 Erdos1066.Lower19_72.OuterClassify
open Erdos1066.Lower19_72.CertRuleS3
open Erdos1066.Lower19_72.CertRuleFast
open Erdos1066.Lower19_72.OuterMntiM1Geom
open Erdos1066.Lower19_72.OuterCornerGeo
open Erdos1066.Lower19_72.OuterMergedTExec
open Erdos1066.Lower19_72.DPPeriodicity
namespace Steps
noncomputable section
variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {I em : Fin (numIntervals C) → ℕ}
  {r0 r : Fin (numIntervals C)} {rule : RuleSpec}
  {t eid pid_in pid_out em_in em_out : ℕ} {is_first : Bool}
namespace Corner
attribute [local irreducible] s3L_gidOf s3R_gidOf s3_gFS s3_gMeta s3_table s3_open6
variable {off N k a : ℕ}


section
variable {K J A : Type}

def Hit (d : List (K × ℤ)) (k : K) (v : ℤ) : Prop := ∃ u, (k,u) ∈ d ∧ v ≤ u

theorem hitCons (d : List (K × ℤ)) (k l : K) (v w : ℤ) :
    Hit ((l,w)::d) k v ↔ Hit d k v ∨ (k = l ∧ v ≤ w) := by
  simp only [Hit,List.mem_cons,Prod.mk.injEq]
  grind

theorem hitFold (xs : List A) (f : List (K × ℤ) → A → List (K × ℤ))
    (k : K) (v : ℤ) (q : A → Prop) (acc : List (K × ℤ))
    (hf : ∀ d i, Hit (f d i) k v ↔ Hit d k v ∨ q i) :
    Hit (xs.foldl f acc) k v ↔ Hit acc k v ∨ ∃ i ∈ xs, q i := by
  induction xs generalizing acc with
  | nil => simp
  | cons i xs ih => rw [List.foldl_cons,ih,hf]; simp [or_assoc]

theorem hitOf [DecidableEq K] {w d : List (K × ℤ)} (h : AssocDP.leBool w d = true)
    {k : K} {v : ℤ} (hm : (k,v) ∈ w) (hv : NEG < v) : Hit d k v := by
  have h' := List.all_eq_true.mp h _ hm
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_le.mpr hv,false_or,List.any_eq_true,
    Bool.and_eq_true] at h'
  obtain ⟨⟨l,u⟩,hl,he,hle⟩ := h'
  dsimp only at he hle
  subst l
  exact ⟨u,hl,hle⟩

theorem hitTo [DecidableEq K] {w d : List (K × ℤ)}
    (h : ∀ k v, (k,v) ∈ w → NEG < v → Hit d k v) : AssocDP.leBool w d = true := by
  refine List.all_eq_true.mpr ?_
  rintro ⟨k,v⟩ hm
  rw [Bool.or_eq_true]
  rcases le_or_gt v NEG with hn|hn
  · exact Or.inl (decide_eq_true hn)
  obtain ⟨u,hu,hv⟩ := h _ _ hm hn
  exact Or.inr (List.any_eq_true.mpr ⟨(k,u),hu,by simp [hv]⟩)

theorem hitTrans [DecidableEq K] {w d y : List (K × ℤ)}
    (h : AssocDP.leBool w d = true) (h' : AssocDP.leBool d y = true) :
    AssocDP.leBool w y = true := by
  apply hitTo
  intro k v hm hv
  obtain ⟨u,hu,hle⟩ := hitOf h hm hv
  obtain ⟨z,hz,hzu⟩ := hitOf h' hu (by omega)
  exact ⟨z,hz,by omega⟩

theorem liftLower [DecidableEq K] [DecidableEq J]
    {P Q : List (List (K × ℤ))} {B : List (List (J × ℤ))}
    {f : List (K × ℤ) → List (J × ℤ)}
    (hf : ∀ {x y}, AssocDP.leBool x y = true → AssocDP.leBool (f x) (f y) = true)
    (hi : poolLeBool AssocDP.leBool P Q = true)
    (ho : poolLeBool AssocDP.leBool B (paretoMap AssocDP.leBool f P) = true) :
    poolLeBool AssocDP.leBool B (paretoMap AssocDP.leBool f Q) = true := by
  refine poolLeBool_paretoMap_of_forall (List.all_eq_true.mpr fun d hd => ?_)
  obtain ⟨w,hw,hl⟩ := List.any_eq_true.mp (List.all_eq_true.mp hi d hd)
  have hp : ∃ y ∈ paretoMap AssocDP.leBool f P, AssocDP.leBool y (f d) = true :=
    soundPool_paretoMap (SA := fun x => x = w)
      (fun _ _ h h' => hitTrans h h')
      (by intro x hx; subst x; exact hf hl) ⟨w,hw,rfl⟩
  obtain ⟨y,hy,hy'⟩ := hp
  obtain ⟨b,hb,hby⟩ := List.any_eq_true.mp (List.all_eq_true.mp ho y hy)
  exact List.any_eq_true.mpr ⟨b,hb,hitTrans hby hy'⟩

theorem hitDP6 (k l : Open6State) (v u : ℤ) (d : DP6) (hv : NEG < v) :
    Hit (DP6.insertMax l u d) k v ↔ Hit d k v ∨ (k = l ∧ v ≤ u) := by
  induction d with
  | nil =>
    rw [DP6.insertMax]
    split
    · simp [Hit]; omega
    · rw [hitCons]
  | cons kv tl ih =>
    obtain ⟨p,w⟩ := kv
    rw [DP6.insertMax,hitCons]
    split
    · rename_i h
      have := eq_of_beq h
      subst p
      rw [hitCons,le_max_iff]
      tauto
    · rw [hitCons,ih]; tauto

theorem hitDP10 (k l : State10) (v u : ℤ) (d : DP10) (hv : NEG < v) :
    Hit (DP10.insertMax l u d) k v ↔ Hit d k v ∨ (k = l ∧ v ≤ u) := by
  induction d with
  | nil =>
    rw [DP10.insertMax]
    split
    · simp [Hit]; omega
    · rw [hitCons]
  | cons kv tl ih =>
    obtain ⟨p,w⟩ := kv
    rw [DP10.insertMax,hitCons]
    split
    · rename_i h
      have := eq_of_beq h
      subst p
      rw [hitCons,le_max_iff]
      tauto
    · rw [hitCons,ih]; tauto
theorem openMono {w d : DP10} {a b c e m : Bool} (h : DP10.leBool w d = true) :
    DP6.leBool (extractRunToOpen6 a b c e m w) (extractRunToOpen6 a b c e m d) = true := by
  apply hitTo
  intro k v hm hv
  let out := fun y : State10 => DP6.norm
      { xp := y.xp, xq := y.xq, cp := y.cp, cq := y.cq, cs := c && (y.xq || y.xt), ne := y.ne } c
  let cost := fun (y : State10) (u : ℤ) => u +
      (if a && b && !m && y.cs then W_N else 0) +
      (if e && !m && y.cr then W_N else 0) +
      (if m && !y.xt && y.ct then W_N else 0)
  have he (z : DP10) : Hit (extractRunToOpen6 a b c e m z) k v ↔
      ∃ kv ∈ z, NEG < kv.2 ∧ k = out kv.1 ∧ v ≤ cost kv.1 kv.2 := by
    unfold extractRunToOpen6
    rw [hitFold (q := fun kv => NEG < kv.2 ∧ k = out kv.1 ∧ v ≤ cost kv.1 kv.2)]
    · simp [Hit]
    · intro acc kv
      dsimp only
      split
      · rename_i hn; simp [not_lt.mpr hn]
      · rename_i hn; rw [hitDP6 _ _ _ _ _ hv]
        rw [and_iff_right (lt_of_not_ge hn)]
  obtain ⟨⟨l,u⟩,hl,hu,heq,hv'⟩ := (he w).mp ⟨v,hm,le_rfl⟩
  obtain ⟨z,hz,huz⟩ := hitOf h hl hu
  refine (he d).mpr ⟨(l,z),hz,lt_of_lt_of_le hu huz,heq,?_⟩
  dsimp only [cost] at hv' ⊢
  omega

theorem midMono {w d : DP6} {a b c e m n : Bool} {z q : ℕ} (h : DP6.leBool w d = true) :
    DP10.leBool (bridgeMid5ToRun a b c e m n z q w) (bridgeMid5ToRun a b c e m n z q d) = true := by
  apply hitTo
  intro k v hm hv
  let F := bridgeMid5Entry a b c e m n z q
  have he (D : DP6) : Hit (bridgeMid5ToRun a b c e m n z q D) k v ↔
      ∃ kv ∈ D, ∃ ch ∈ mid5Choices, ∃ u, F kv.1 kv.2 ch = some (k,u) ∧ v ≤ u := by
    unfold bridgeMid5ToRun
    rw [hitFold (q := fun kv => ∃ ch ∈ mid5Choices, ∃ u, F kv.1 kv.2 ch = some (k,u) ∧ v ≤ u)]
    · simp [Hit]
    · intro acc kv
      rw [hitFold (q := fun ch => ∃ u, F kv.1 kv.2 ch = some (k,u) ∧ v ≤ u)]
      intro A ch
      dsimp only [F]
      cases hc : bridgeMid5Entry a b c e m n z q kv.1 kv.2 ch with
      | none => simp
      | some y =>
        obtain ⟨l,u⟩ := y
        simp only [hitDP10 _ _ _ _ _ hv]
        simp [eq_comm]
  obtain ⟨⟨l,u⟩,hl,ch,hch,r,hr,hrv⟩ := (he w).mp ⟨v,hm,le_rfl⟩
  have hu : NEG < u := by
    by_contra! hn
    simp [F,bridgeMid5Entry,hn] at hr
  obtain ⟨z',hz,huz⟩ := hitOf h hl hu
  refine (he d).mpr ⟨(l,z'),hz,ch,hch,?_⟩
  simp only [F,bridgeMid5Entry,not_le.mpr hu,not_le.mpr (lt_of_lt_of_le hu huz),
    decide_false,Bool.false_or] at hr ⊢
  split at hr
  · contradiction
  rename_i hn
  rw [ite_eq_right hn]
  injection hr with heq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
  exact ⟨_,rfl,by omega⟩

end

section
variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)
local notation "iid" => s3_edgeIid.get eid

variable (l : SubStripCtx C r 0 N) (x : SubStripCtx C r off N)

theorem firstL (hsm : l.subConc 0 (N+1) < 600*ddeg) (hex : Bool) :
    gl l hex 0 = initialL (subEffCol l false hex 0) := by
  have hn := l.sub_colState_ne_st3 hsm 0
  simp only [gl,ctrl,state,Bool.false_eq_true,↓reduceIte,project,l1,nc,initialL,
    SubStripCtx.subRawState,frozenInit]
  cases he : l.subColState 0 <;> first | exact (hn he).elim |
    (simp [subEffCol, he, FrozenState.total,runDefect,V10ColState.is3,lstate,clip])
  all_goals first | rfl | (split_ifs <;> simp_all <;> rfl)

theorem firstR (hsm : x.subConc 0 (N+1) < 600*ddeg) (hex : Bool) (a cls : ℕ) :
    gr x hex a cls 0 = initialR a cls (subEffCol x hex false 0) := by
  have hn := x.sub_colState_ne_st3 hsm 0
  simp only [gr,ctrl,state,↓reduceIte,project,nc,initialR,subEffRawState,
    SubStripCtx.subRawState,frozenInit]
  cases he : x.subColState 0 <;> first | exact (hn he).elim | simp [FrozenState.total,runDefect,V10ColState.is3,clip,rstate]

def leftFlag (x : SubStripCtx C r off N) :=
  let s := x.subRawState (N-1)
  decide (2 ≤ N) && !s.leftBusy

def leftTau (x : SubStripCtx C r off N) :=
  !leftFlag x && decide (4 ≤ N) && (x.subRawState (N-1)).total == 1 &&
    nc x 0 (N-1) == 1 && l1 x (N-1) == 3

def leftClass (x : SubStripCtx C r off N) :=
  if leftFlag x then 1 else if leftTau x then 2 else 0

def rightFlag (x : SubStripCtx C r off N) (a : ℕ) :=
  let s := x.subRawState (N-1)
  decide (2 ≤ N) && s.prev == .st2 && decide (2 ≤ if a = 0 then s.age else ((N-1 : ℕ) : ℤ))

def rightTau (x : SubStripCtx C r off N) (a : ℕ) :=
  let s := x.subRawState (N-1)
  !rightFlag x a && decide (3 ≤ N) && nc x a (N-1) == 1 && s.prev == .st2 &&
    decide ((if a = 0 then s.age else ((N-1 : ℕ) : ℤ)) = 1) && s.prevPrev == .st2 && s.merged

def idx (cls : ℕ) (rf rt : Bool) : ℕ :=
  if cls == 1 && rf then 6 else if cls == 1 then 5 else if rf then 4 else if cls == 2 then 1 else if rt then 2 else 0

theorem leftPaths (hs : cid ∈ S) (hN : 1 ≤ N) (hsm : l.subConc 0 (N+1) < 600*ddeg) (hex : Bool) :
    poolLeBool DP6.leBool
      (s3_open6 iid (l.subRawState (N-1)).total (leftClass l) (subEffCol l false hex (N-1)).hasR)
      (toOpen l pid_in t em_in hex) = true := by
  let p := leftPath l pid_in t em_in hex
  let g := gl l hex
  have he : ∀ j, (if hex then subEffCol l false true else l.subColState) j =
      subEffCol l false hex j := by intro j; cases hex <;> simp [subEffCol_false]
  have h1 : subEffCol l false hex 0 ≠ .st1L := by
    have hh := r30_sub_colState_zero_ne_st1L l hN
    simp only [subEffCol]; split_ifs <;> simp_all
  obtain ⟨h0,hstart⟩ := initLeft X hs _ (subEffCol_ne_st3 l hsm false hex 0) h1
  rw [← firstL l hsm hex] at h0
  have hi := (s3_edge_sound X.heid X.hspec (isS hs)).1
  have ht := l.sub_raw_total_le_one hsm (n := N-1) (by omega)
  have hb (k) (hk : k < N) := bound l false hex hsm hk (a := 0) (by omega)
  obtain ⟨hg,hed⟩ := prefixEdges (N := N-1) (T := s3_table iid) (g := g) (p := p.param) h0 (by
    intro j hj hjg
    dsimp only [p,leftPath]
    rw [he]
    exact (s3L_step_mem iid (hb j (by omega)) (min_le_left _ _) (l1_le l j) (nc_le l 0 j)
      hjg (subEffCol_ne_st3 l hsm false hex (j+1)) (lmem l hex hsm (by omega : j+1 < N))).2)
  have hlow := runLower (s3_closedOK hi) (g := g) (P := p) (N := N-1) (by
    dsimp only [p,g,leftPath]
    rw [firstL l hsm hex,he]
    exact hstart) hed
  have hreq : (ctrl l false hex 0 (N-1)).reqNext = false := by
    change (l.subRawState (N-1)).reqNext = false
    apply Bool.eq_false_iff.mpr
    intro h
    have := (l.subRawState_reqNext hsm (by omega) h).1
    omega
  have hc : (ctrl l false hex 0 (N-1)).rClosed + (ctrl l false hex 0 (N-1)).rTele =
      (l.subRawState (N-1)).total := by simp only [ctrl,project,(total_eq l false hex _).1,zero_add,add_zero]
  have hh := (s3_edge_sound X.heid X.hspec (isS hs)).2.2.2.2.2.2.1
    _ _ _ _ (hb (N-1) (by omega)) (min_le_left _ _) (l1_le l _) (nc_le l 0 _) hreq (by omega) hg
  have h2 : (1 ≤ min 4 (N-1)) = (2 ≤ N) := propext (by omega)
  have h4 : (3 ≤ min 4 (N-1)) = (4 ≤ N) := propext (by omega)
  dsimp only at hh
  simp only [hc,h2,h4] at hh
  have hcol : (if hex then subEffCol l false true (N-1) else l.subColState (N-1)) =
      subEffCol l false hex (N-1) := by cases hex <;> simp [subEffCol_false]
  have hL : (ctrl l false hex 0 (N-1)).prev.hasL = (l.subRawState (N-1)).prev.hasL := by
    rw [l.subRawState_prev]; exact subEffCol_hasL_last l hex _
  rw [hL] at hh
  unfold toOpen
  dsimp only
  rw [hcol]
  exact liftLower (fun h => openMono h) hlow hh

theorem rightPaths (hs : cid ∈ S) (hN : 1 ≤ N) (hsm : x.subConc 0 (N+1) < 600*ddeg)
    (hex : Bool) (cls : ℕ) (P : List DP10)
    (ht : a + (x.subRawState (N-1)).total = 1)
    (hc : cls ≤ 2) (hnot : ¬ (cls = 2 ∧ a = 0))
    (hstart : poolLeBool DP10.leBool
      ((s3_table iid).poolAt (initialR a cls (subEffCol x hex false 0))) P = true)
    (hne : cid ≠ 355)
    (hi : s3CidIdx cid = idx cls (rightFlag x a) (rightTau x a)) :
    exitBound pid_out em_out N (subEffRawState x hex (N-1)) ((rightPath x hex P).run (N-1)) := by
  let p := rightPath x hex P
  let g := gr x hex a cls
  obtain ⟨hiid,_,_,_,_,_,_,_,_,_,hbr,_,he⟩ := s3_edge_sound X.heid X.hspec (isS hs)
  have h0 := (hbr a cls false false false _ (by omega) hc hnot
      (subEffCol_ne_st3 x hsm hex false 0) (by simp)).2.1
  change initialR a cls (subEffCol x hex false 0) < s3_NG at h0
  rw [← firstR x hsm hex a cls] at h0 hstart
  have hb (k) (hk : k < N) := bound x true hex hsm hk ht.le
  obtain ⟨hg,hed⟩ := prefixEdges (N := N-1) (T := s3_table iid) (g := g) (p := p.param) h0 (by
    intro j hj hjg
    have hj' : (if hex then subEffRawState x true else x.subRawState) j = subEffRawState x hex j := by
      cases hex <;> simp [subEffRawState_false]
    dsimp only [p,rightPath]
    rw [hj']
    exact (s3R_step_mem iid (hb j (by omega)) hc (min_le_left _ _) (nc_le x a j)
      hjg (x.sub_colState_ne_st3 hsm (j+1)) (rmem x hex cls hsm ht.le (by omega : j+1 < N))).2)
  have hlow := runLower (s3_closedOK hiid) (g := g) (P := p) (N := N-1) hstart hed
  let s := ctrl x true hex a (N-1)
  have htot : s.rClosed + s.rTele = 1 := by
    simp only [s,ctrl,project,(total_eq x true hex _).1,add_zero,ht]
  have h2 : (1 ≤ min 4 (N-1)) = (2 ≤ N) := propext (by omega)
  have h3 : (2 ≤ min 4 (N-1)) = (3 ≤ N) := propext (by omega)
  have hp : (s.prev == .st2) = ((x.subRawState (N-1)).prev == .st2) := by
    rw [x.subRawState_prev]; exact (bits x (a := a) true hex _).1
  have hpp : (s.prevPrev == .st2) = ((x.subRawState (N-1)).prevPrev == .st2) := by
    change ((subEffRawState x hex (N-1)).prevPrev == .st2) = _
    generalize N-1 = j
    rcases j with _|_|j
    · rfl
    · rw [x.subRawState_prevPrev 0]
      change (subEffCol x hex false 0 == .st2) = _
      rw [← rprev]; exact (bits x (a := a) true hex 0).1
    · rfl
  have hmerge : s.merged = (x.subRawState (N-1)).merged := by
    change (subEffRawState x hex (N-1)).merged = _
    generalize N-1 = j
    rcases j with _|_|j <;> rfl
  have hag : s.age = min 2 (if a = 0 then (x.subRawState (N-1)).age else ((N-1 : ℕ) : ℤ)) := by
    simp only [s,ctrl,project,(total_eq x true hex _).2.1]; split <;> rfl
  have hge : (2 ≤ s.age) = (2 ≤ if a = 0 then (x.subRawState (N-1)).age else ((N-1 : ℕ) : ℤ)) :=
    propext (by omega)
  have heq : (s.age = 1) = ((if a = 0 then (x.subRawState (N-1)).age else ((N-1 : ℕ) : ℤ)) = 1) :=
    propext (by omega)
  have h3p : s.prev.is3 = false := by
    have hn : s.prev ≠ .st3 := by
      change (state x true hex (N-1)).prev ≠ .st3
      rw [rprev]; exact subEffCol_ne_st3 x hsm hex false _
    cases hc' : s.prev <;> first | rfl | exact (hn hc').elim
  have hx := he cls (min 4 (N-1)) (nc x a (N-1)) s (hb _ (by omega)) hc
    (min_le_left _ _) (nc_le x a _) htot hg hne (by
      simp only [h2,h3,hp,hpp,hmerge,hge,heq]
      exact hi)
  simp only [h2,h3p] at hx
  exact exitLower hlow hx

end

section
variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)
local notation "iid" => s3_edgeIid.get eid
variable {L R : ℕ} (l : SubStripCtx C r 0 L) (x : SubStripCtx C r L R)

theorem leftCaps : leftClass l ≤ 2 ∧ ¬(leftClass l = 2 ∧ (l.subRawState (L-1)).total = 0) := by
  unfold leftClass
  split
  · omega
  split
  · rename_i h
    simp only [leftTau,Bool.and_eq_true,beq_iff_eq] at h
    omega
  · omega

theorem bridge (hs : cid ∈ S) (hL : 1 ≤ L) (hR : 1 ≤ R)
    (hsm : l.subConc 0 (L+1) < 600*ddeg) (hsm' : x.subConc 0 (R+1) < 600*ddeg)
    (u : Plane) (hex : Bool)
    (hh : hex = true → (subEffCol l false true (L-1)).hasR = true ∧
       (subEffCol x true false 0).hasL = true) :
    poolLeBool DP10.leBool ((s3_table iid).poolAt
      (initialR (l.subRawState (L-1)).total (leftClass l) (subEffCol x hex false 0)))
      (mid5 l x u hex (toOpen l pid_in t em_in hex)) = true := by
  classical
  have hleft := leftPaths X l hs hL hsm hex
  obtain ⟨_,_,_,_,_,_,_,hbr,_⟩ := s3_edge_sound X.heid X.hspec (isS hs)
  have ht := l.sub_raw_total_le_one hsm (n := L-1) (by omega)
  obtain ⟨hc,hn⟩ := leftCaps l
  cases hex
  · let sl := decide (∃ s, subRightSlot l false false (L-1) = some s ∧ dist u s = 1)
    let sr := decide (∃ s, subLeftSlot x false false 0 = some s ∧ dist u s = 1)
    have hsl : sl = true → (l.subColState (L-1)).hasR = true := by
      intro h
      obtain ⟨p,hp,_⟩ := of_decide_eq_true h
      have := sub_rightSlot_isSome l false false (i := L-1) (by omega)
      rw [subEffCol_false,hp] at this
      exact this.symm
    have hsr : sr = true → (x.subColState 0).hasL = true := by
      intro h
      obtain ⟨p,hp,_⟩ := of_decide_eq_true h
      have := sub_leftSlot_isSome x false false (i := 0) (by omega)
      rw [subEffCol_false,hp] at this
      exact this.symm
    have h3 := x.sub_colState_ne_st3 hsm' 0
    have hb := (hbr _ _ _ (decide (dist u (ivQ C r L) = 1))
      (decide (dist u (ivQ C r (L+1)) = 1)) sl sr false _ ht hc hn h3 hsl hsr (by simp)).2.2
    rw [qext h3] at hb
    rw [subEffCol_false] at hleft ⊢
    exact liftLower (fun h => midMono h) hleft hb
  · obtain ⟨hl,hr⟩ := hh rfl
    have h3 := subEffCol_ne_st3 x hsm' true false 0
    have hb := (hbr _ _ true true true true true true _ ht hc hn h3 (fun _ => rfl)
      (fun _ => hr) (fun _ => ⟨rfl,hr,rfl,rfl,rfl,rfl⟩)).2.2
    rw [hr,qext h3] at hb
    rw [hl] at hleft
    exact liftLower (fun h => midMono h) hleft hb

theorem solve5 (hs : cid ∈ S) (hL : 1 ≤ L) (hR : 1 ≤ R)
    (hD : intLen C r = L+R+2) {u : Plane}
    (d : M5CornerData C r L u) (hM5 : M5iSubCtx C r L R u l x)
    (hfam : IntervalNodeFamily C r .m5i)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (ht : (l.subRawState (L-1)).total + (x.subRawState (R-1)).total = 1)
    (hne : cid ≠ 355)
    (hi : s3CidIdx cid = idx (leftClass l) (rightFlag x (l.subRawState (L-1)).total)
      (rightTau x (l.subRawState (L-1)).total)) :
    bound5 l x u pid_in pid_out t em_in em_out := by
  have hd := ddeg_pos
  have hnnL := subStrip_subConc_nonneg l
  have hnnR := subStrip_subConc_nonneg x
  have hsmallL : l.subConc 0 (L + 1) < 600 * ddeg := by push_cast at hT; linarith [hM5.1]
  have hsmallR : x.subConc 0 (R + 1) < 600 * ddeg := by push_cast at hT; linarith [hM5.1]
  have hdeg_clean : ∀ j, 1 ≤ j → j < intLen C r → j ≠ L + 1 →
      (unitNbs M.X (ivP C r j)).card = 4 := by
    cases hfam with
    | m5i _ c _ _ h5 _ =>
      intro j hj1 hj2 hjne
      have hc_eq : c.val = L := by
        by_contra hne
        have h4 := h5.2 ⟨L, by omega⟩ (fun h => hne (congrArg Fin.val h).symm)
        change (unitNbs M.X (ivP C r (L + 1))).card = 4 at h4
        have h5' := d.hdeg; omega
      have hne' : (⟨j - 1, by omega⟩ :
          Fin (intLen C r - 1)) ≠ c := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have h4 := h5.2 ⟨j - 1, by omega⟩ hne'
      simpa only [show j - 1 + 1 = j by omega] using h4
  have htri : ∀ j < intLen C r,
      isTriEdge M.X C (intVert C r j) := by
    cases hfam with
    | m5i _ _ _ _ _ htri' => intro j hj; exact htri' ⟨j, hj⟩
  let hex := decide ((unitNbs M.X u).card = 6)
  have hp : hex = true → (subEffCol l false true (L-1)).hasR = true ∧
      (subEffCol x true false 0).hasL = true := by
    intro h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hsl,hsr,_⟩ :=
      r30_m5i_hex_pin_flanks hL hR hD d l hsmallL x hsmallR hM5 hdeg_clean htri (of_decide_eq_true h)
    rw [← sub_rightSlot_isSome l false true (by omega : L-1 < L),
      ← sub_leftSlot_isSome x true false hR,hsl,hsr]
    exact ⟨rfl,rfl⟩
  obtain ⟨hc,hn⟩ := leftCaps l
  intro _
  exact rightPaths X x hs hR hsmallR hex (leftClass l) _ ht hc hn
    (bridge X l x hs hL hR hsmallL hsmallR u hex hp) hne hi

theorem solveL (hs : cid ∈ S) (hL : 2 ≤ L)
    (hsm : l.subConc 0 (L+1) < 600*ddeg)
    (ht : (l.subRawState (L-1)).total = a)
    (hc : leftClass l = lclass cid a) :
    ntLeft l iid a (lclass cid a) pid_in t em_in := by
  have hb := leftPaths X l hs (by omega) hsm false
  rw [ht,hc,subEffCol_false] at hb
  unfold ntLeft ntLPath
  simp only [show L ≠ 1 by omega,↓reduceIte]
  exact hb

theorem solveR (hs : cid ∈ S) (y : SubStripCtx C r (L+1) R) (hR : 2 ≤ R)
    (hsm : y.subConc 0 (R+1) < 600*ddeg) (ht : a + (y.subRawState (R-1)).total = 1)
    (hne : cid ≠ 355)
    (hi : s3CidIdx cid = idx (lclass cid a) (rightFlag y a) (rightTau y a)) :
    ntRight y iid a (lclass cid a) pid_out em_out := by
  have hb := rightPaths X y hs (by omega) hsm false (lclass cid a)
    ((s3_table iid).poolAt (initialR a (lclass cid a) (y.subColState 0))) ht
    (by unfold lclass; split_ifs <;> omega) (classBound _ _) (by
      rw [subEffCol_false]; exact assocRefl _) hne hi
  rw [subEffRawState_false] at hb
  exact hb

end

section

variable (x : SubStripCtx C r off N)

theorem leftFlag_eq :
    (decide (2 ≤ N) && (x.subRawState (N-1)).leftFree N) = leftFlag x := by
  simp [FrozenState.leftFree,leftFlag]

theorem rightFlag_eq (hsm : x.subConc 0 (N+1) < 600*ddeg)
    (ht : a + (x.subRawState (N-1)).total = 1) :
    (decide (3 ≤ N) && (x.subRawState (N-1)).rightFree N) = rightFlag x a := by
  apply Bool.eq_iff_iff.mpr
  simp only [rightFlag,FrozenState.rightFree,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,beq_iff_eq]
  by_cases ha : a = 0
  · rw [ite_eq_left ha]
    have hage : 2 ≤ (x.subRawState (N-1)).age → 3 ≤ N := by
      intro h
      by_cases h0 : N = 0
      · rw [show N-1 = 0 by omega] at h
        change 2 ≤ (0 : ℤ) at h
        omega
      have := (x.subRawState_age_ge_two_lag hsm (by omega) h).1
      omega
    by_cases hp : (x.subRawState (N-1)).prev = .st2 <;> simp [hp]; omega
  · rw [ite_eq_right ha]
    by_cases hp : (x.subRawState (N-1)).prev = .st2 <;> simp [hp]; omega

theorem rightFlag_nt (hsm : x.subConc 0 (N+1) < 600*ddeg)
    (ht : a + (x.subRawState (N-1)).total = 1)
    (h : ¬ (N = 2 ∧ a = 1 ∧ x.subColState (N-1) = .st2)) :
    (decide (2 ≤ N) && (x.subRawState (N-1)).rightFree N) = rightFlag x a := by
  rw [← rightFlag_eq x hsm ht]
  by_cases h2 : N = 2
  · have hz : (x.subRawState (N-1)).total = 0 → x.subColState (N-1) ≠ .st2 :=
      fun he hc => h ⟨h2,by omega,hc⟩
    have ha : ¬2 ≤ (x.subRawState (N-1)).age := by
      intro he
      have := (x.subRawState_age_ge_two_lag hsm (by omega) he).1
      omega
    by_cases h0 : (x.subRawState (N-1)).total = 0
    · simp [FrozenState.rightFree,x.subRawState_prev,hz h0]
    · simp [FrozenState.rightFree,h0,ha]
  · simp only [show (2 ≤ N) = (3 ≤ N) by exact propext (by omega)]

theorem leftClass_one : leftClass x = 1 ↔ leftFlag x = true := by
  unfold leftClass
  split_ifs <;> simp_all

theorem activeIdx {n b : ℕ} {rf rt : Bool}
    (hl : ((n = 359 ∨ n = 361) ↔ b = 1))
    (hr : ((n = 357 ∨ n = 361) ↔ rf = true))
    (h : n = 359 ∨ n = 357 ∨ n = 361) :
    s3CidIdx n = idx b rf rt := by
  rcases h with rfl|rfl|rfl
  · have hb := hl.mp (Or.inl rfl)
    have hf : rf = false := Bool.eq_false_iff.mpr (fun e => by have := hr.mpr e; omega)
    rw [hb,hf]; rfl
  · have hb : b ≠ 1 := fun e => by have := hl.mpr e; omega
    have hf := hr.mp (Or.inl rfl)
    simp only [idx, Bool.and_eq_true, beq_iff_eq,hb,false_and,↓reduceIte,hf]; rfl
  · rw [hl.mp (Or.inr rfl),hr.mp (Or.inr rfl)]; rfl

theorem labelIff {n b : ℕ} {rf rt : Bool} (hs : n ∈ S) (hne : n ≠ 355)
    (hl : ((n = 359 ∨ n = 361) ↔ b = 1))
    (hr : ((n = 357 ∨ n = 361) ↔ rf = true)) :
    s3CidIdx n = idx b rf rt ↔
      ((n = 352 ∨ n = 353 ∨ n = 354) →
        (n = 353 ↔ b = 2) ∧ (n = 354 ↔ b ≠ 2 ∧ rt = true)) := by
  by_cases h : n = 359 ∨ n = 357 ∨ n = 361
  · exact iff_of_true (activeIdx hl hr h) (by intro hc; omega)
  have hb : b ≠ 1 := fun e => by have := hl.mpr e; omega
  have hf : rf = false := Bool.eq_false_iff.mpr (fun e => by have := hr.mpr e; omega)
  simp only [S,List.mem_cons,List.not_mem_nil,or_false] at hs
  have hn : n = 352 ∨ n = 353 ∨ n = 354 := by omega
  rcases hn with rfl|rfl|rfl <;> cases rt <;>
    simp only [idx, Bool.and_eq_true, beq_iff_eq,hb,hf,false_and,↓reduceIte,
      show s3CidIdx 352 = 0 by rfl, show s3CidIdx 353 = 1 by rfl, show s3CidIdx 354 = 2 by rfl,
      Bool.false_eq_true] <;> split_ifs <;> simp_all

end
def Fit5 (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  (IntervalNodeFamily C r .m5i ∧
    ∃ (L4 R4 : ℕ) (u5 : Plane) (ctxL : SubStripCtx C r 0 L4) (ctxR : SubStripCtx C r L4 R4) (lf rf : Bool),
      s3CidIdx n = idx (leftClass ctxL) (rightFlag ctxR (ctxL.subRawState (L4-1)).total)
        (rightTau ctxR (ctxL.subRawState (L4-1)).total) ∧
      1 ≤ L4 ∧ 1 ≤ R4 ∧ intLen C r = L4 + R4 + 2 ∧
      OuterV10CornerCompose.M5CornerData C r L4 u5 ∧ M5iSubCtx C r L4 R4 u5 ctxL ctxR ∧
      (ctxL.subRawState (L4 - 1)).total + (ctxR.subRawState (R4 - 1)).total = 1 ∧
      lf = (decide (2 ≤ L4) && (ctxL.subRawState (L4 - 1)).leftFree L4) ∧
      rf = (decide (3 ≤ R4) && (ctxR.subRawState (R4 - 1)).rightFree R4) ∧
      n ≠ 355 ∧
      ((n = 359 ∨ n = 361) ↔ lf = true) ∧
      ((n = 357 ∨ n = 361) ↔ rf = true) ∧
      ((n = 352 ∨ n = 353 ∨ n = 354) →
        lf = false ∧ rf = false ∧
        (n = 353 ↔ 4 ≤ L4 ∧ L1TauAt C r) ∧
        (n = 354 ↔ ¬ (4 ≤ L4 ∧ L1TauAt C r) ∧ 3 ≤ R4 ∧
          ctxR.SubIsPipe2Step (R4 - 3) ∧ RFreeAt C r (intLen C r - 3))) ∧
      (lf = true → 2 ≤ L4 ∧ LFreeAt C r) ∧
      (rf = true → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3)))

def FitNt (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (n : ℕ) : Prop :=
  (IntervalNodeFamily C r .mnti ∧
    ∃ (L4 R4 : ℕ) (wA wB : Plane) (totL totR : ℕ) (lf rf : Bool),
      intLen C r = L4 + R4 + 3 ∧ MntiCornerData C r L4 wA wB ∧
      totL + totR = 1 ∧
      (L4 = 0 → totL = 0 ∧ lf = false) ∧
      (1 ≤ L4 → ∃ ctxL : SubStripCtx C r 0 L4, MntiLeftCtx C r L4 wA ctxL ∧
        (2 ≤ L4 → ctxL.subConc 0 (L4+1) < 600*ddeg → leftClass ctxL = lclass n totL) ∧
        (ctxL.subRawState (L4 - 1)).total = totL ∧
        lf = (decide (2 ≤ L4) && (ctxL.subRawState (L4 - 1)).leftFree L4)) ∧
      (R4 = 0 → totR = 0 ∧ rf = false) ∧
      (1 ≤ R4 → ∃ ctxR : SubStripCtx C r (L4 + 1) R4, MntiRightCtx C r L4 R4 wB ctxR ∧
        (2 ≤ R4 → ctxR.subConc 0 (R4+1) < 600*ddeg →
          s3CidIdx n = idx (lclass n totL) (rightFlag ctxR totL) (rightTau ctxR totL)) ∧
        (ctxR.subRawState (R4 - 1)).total = totR ∧
        rf = (decide (2 ≤ R4) && (ctxR.subRawState (R4 - 1)).rightFree R4)) ∧
      n ≠ 355 ∧
      ((n = 359 ∨ n = 361) ↔ lf = true) ∧
      ((n = 357 ∨ n = 361) ↔ rf = true) ∧
      ((n = 352 ∨ n = 353 ∨ n = 354) →
        lf = false ∧ rf = false ∧
        (n = 353 ↔ 4 ≤ L4 ∧ L1TauAt C r) ∧
        (n = 354 ↔ ¬ (4 ≤ L4 ∧ L1TauAt C r) ∧
          ∃ ctxR : SubStripCtx C r (L4 + 1) R4, MntiRightCtx C r L4 R4 wB ctxR ∧
            3 ≤ R4 ∧ ctxR.SubIsPipe2Step (R4 - 3) ∧ RFreeAt C r (intLen C r - 3))) ∧
      (lf = true → 2 ≤ L4 ∧ LFreeAt C r) ∧
      (rf = true → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3)))

variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)
local notation "rr" => cycShift (numIntervals_pos C) r0 t

theorem fit5Step (hs : cid ∈ S) (h : Fit5 C rr cid) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  obtain ⟨hf,L,R,u,l,a,lf,rf,hi,hl,hr,hD,d,hctx,ht,_,_,hne,lli,rri,hff,hfl,hfr⟩ := h
  have hp := solve5 X l a hs hl hr hD d hctx hf (selected X hs).1.1 ht hne hi
  refine step5 X rfl hs hf hl hr hD (selected X hs).1.1 d l a hctx ?_ ?_ hp
  · intro h1
    rcases in1 X hs h1 with h | (h | h)
    · exact hfl (lli.mp h)
    · obtain ⟨h4,hτ⟩ := (hff (Or.inr (Or.inl h))).2.2.1.mp h
      exact ⟨by omega,hτ.1⟩
    · exact (hne h).elim
  · intro h1
    rcases out1 X hs h1 with h | (h | h)
    · exact hfr (rri.mp h)
    · obtain ⟨_,h3,_,hfR⟩ := (hff (Or.inr (Or.inr h))).2.2.2.mp h
      exact ⟨by omega,hfR⟩
    · exact (hne h).elim

theorem fitNtStep (hs : cid ∈ S) (h : FitNt C rr cid) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  obtain ⟨hf,L,R,wA,wB,a,b,lf,rf,hfct⟩ := h
  obtain ⟨hD,d,hsum,hl0,hl,hr0,hr,hne,lli,rri,hff,hfl,hfr⟩ := hfct
  have hL : L ≤ 1 → ¬ (cid = 359 ∨ cid = 361) := fun h e => by have := (hfl (lli.mp e)).1; omega
  have hR : R ≤ 1 → ¬ (cid = 357 ∨ cid = 361) := fun h e => by have := (hfr (rri.mp e)).1; omega
  have hc : R ≤ 1 → a = 1 →
      ((cid = 359 ∧ lclass cid a = 1) ∨ (cid = 353 ∧ lclass cid a = 2) ∨
      (cid = 352 ∧ lclass cid a = 0)) := by
    intro hR1 ha
    have h354 : cid ≠ 354 := by
      intro h
      obtain ⟨_,_,_,h3,_⟩ := (hff (Or.inr (Or.inr h))).2.2.2.mp h
      omega
    have hnot := hR hR1
    simp only [S,List.mem_cons,List.not_mem_nil,or_false] at hs
    unfold lclass
    split_ifs <;> omega
  refine stepNt X rfl hs hf hD (selected X hs).1.1 d ?_ ?_ (totL := a) (cls := lclass cid a)
    (by omega) (by unfold lclass; split_ifs <;> omega)
    (classBound cid a) ?_ ?_ ?_ ?_
  · intro h1
    rcases in1 X hs h1 with h | (h | h)
    · exact hfl (lli.mp h)
    · obtain ⟨h4,hτ⟩ := (hff (Or.inr (Or.inl h))).2.2.1.mp h
      exact ⟨by omega,hτ.1⟩
    · exact (hne h).elim
  · intro h1
    rcases out1 X hs h1 with h | (h | h)
    · exact hfr (rri.mp h)
    · obtain ⟨_,_,_,h3,_,hfR⟩ := (hff (Or.inr (Or.inr h))).2.2.2.mp h
      exact ⟨by omega,hfR⟩
    · exact (hne h).elim
  · intro h
    have hz := (hl0 h).1
    exact ⟨hz, by simp [lclass,hL (by omega),hz]⟩
  · intro h
    obtain ⟨l,hlc,hal,ht,he⟩ := hl h
    refine ⟨l,hlc,fun hsm => ?_⟩
    by_cases h2 : 2 ≤ L
    · exact solveL X l hs h2 hsm ht (hal h2 hsm)
    have hone : L = 1 := by omega
    subst L
    have hz : a = 0 := ht.symm.trans (shortTotal l hsm)
    rw [hz,show lclass cid 0 = 0 by simp [lclass,hL (by omega)]]
    exact shortL X hs l hsm
  · intro h
    have := (hr0 h).1
    exact ⟨by omega,hc (by omega) (by omega)⟩
  · intro h
    obtain ⟨l,hlc,hal,ht,he⟩ := hr h
    refine ⟨l,hlc,fun hsm => ?_⟩
    by_cases h2 : 2 ≤ R
    · exact solveR X hs l h2 hsm (ht.symm ▸ hsum : a + (l.subRawState (R-1)).total = 1) hne (hal h2 hsm)
    have hone : R = 1 := by omega
    subst R
    have hz : b = 0 := ht.symm.trans (shortTotal l hsm)
    have ha : a = 1 := by omega
    have hcl := hc (by omega) ha
    subst a
    exact shortR X hs l hsm hcl


theorem fit5Pass : Covers Fit5 := by
  intro M C I em r rule t id a b c d f X hs h
  exact fit5Step X hs h

theorem fitNtPass : Covers FitNt := by
  intro M C I em r rule t id a b c d f X hs h
  exact fitNtStep X hs h
