module

public import Erdos1066.Lower19_72_R34CTwo
public import Erdos1066.Lower19_72_R34CQuick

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
variable {off N k a : ℕ}

namespace Repair
namespace End34
attribute [local irreducible] s3L_gidOf s3R_gidOf s3_gFS s3_gMeta s3_table s3_open6 s3_midNt
variable (X : ContextB C CertData.nodeGeom I em r0 rule t eid pid_in pid_out em_in em_out is_first)
local notation "cid" => v10DPCanon (rule.nodes[t]'X.ht)
local notation "iid" => s3_edgeIid.get eid
local notation "rr" => cycShift (numIntervals_pos C) r0 t
variable {L R : ℕ} (l : SubStripCtx C r 0 L) (x : SubStripCtx C r L R)


theorem joinBound {K J : Type} [DecidableEq J]
    {P Q : List K} {B : List (List (J × ℤ))} {f : K → List (J × ℤ)}
    (hp : poolLeBool AssocDP.leBool B (paretoMap AssocDP.leBool f P) = true)
    (hq : poolLeBool AssocDP.leBool B (paretoMap AssocDP.leBool f Q) = true) :
    poolLeBool AssocDP.leBool B (paretoMap AssocDP.leBool f (P ++ Q)) = true := by
  have pass {T : List K} (h : poolLeBool AssocDP.leBool B (paretoMap AssocDP.leBool f T) = true)
      (d : K) (hd : d ∈ T) : B.any (fun b => AssocDP.leBool b (f d)) = true := by
    have hu : ∃ y ∈ paretoMap AssocDP.leBool f T, AssocDP.leBool y (f d) = true :=
      soundPool_paretoMap (SA := fun x => x = d) (fun _ _ h h' => hitTrans h h')
        (by
          intro x hx
          subst x
          refine List.all_eq_true.mpr fun p hp => ?_
          rw [Bool.or_eq_true]; right
          exact List.any_eq_true.mpr ⟨p,hp,by simp⟩) ⟨d,hd,rfl⟩
    obtain ⟨y,hy,hle⟩ := hu
    obtain ⟨b,hb,hby⟩ := List.any_eq_true.mp (List.all_eq_true.mp h _ hy)
    exact List.any_eq_true.mpr ⟨b,hb,hitTrans hby hle⟩
  apply poolLeBool_paretoMap_of_forall
  apply List.all_eq_true.mpr
  intro d hd
  exact (List.mem_append.mp hd).elim (pass hp d) (pass hq d)

theorem addGood {i g : ℕ} {P : List DP6} {s : Bool}
    (he : s = (s3_gFS.get g).prev.hasR)
    (hl : poolLeBool DP6.leBool (prepare i g) P = true) :
    poolLeBool DP6.leBool (s3_open6 i 1 2 s ++ remain i g) P = true := by
  subst s
  apply List.all_eq_true.mpr
  intro d hd
  obtain ⟨z,hz,hzd⟩ := List.any_eq_true.mp (List.all_eq_true.mp hl _ hd)
  apply List.any_eq_true.mpr
  by_cases hx : poolLeBool DP6.leBool (s3_open6 i 1 2 (s3_gFS.get g).prev.hasR) [z] = true
  · obtain ⟨b,hb,hbz⟩ := List.any_eq_true.mp (List.all_eq_true.mp hx z (by simp))
    exact ⟨b,List.mem_append_left _ hb,hitTrans hbz hzd⟩
  · exact ⟨z,List.mem_append_right _ (List.mem_filter.mpr ⟨hz,by simp [hx]⟩),hzd⟩

def Ready (i : ℕ) (s : Bool) (P : List DP6) : Prop :=
  poolLeBool DP6.leBool (s3_open6 i 1 2 s) P = true ∨
  ∃ Q : List DP6, poolLeBool DP6.leBool (s3_open6 i 1 2 s ++ Q) P = true ∧
    ntmid i s Q = true ∧ five s Q (init i) = true

theorem ready (hs : cid ∈ S) (hc : cid = 353) (hsm : l.subConc 0 (L+1) < 600*ddeg)
    (hex : Bool) {u : Plane}
    (hU : ∀ i : Fin L, l.U i = if i.val + 1 < L then v10Upper C r (i.val + 1)
      else (v10Upper C r (i.val+1)).erase u)
    (hcl : 4 ≤ L → CleanAt C r 0) (h : 4 ≤ L ∧ L1TauAt C r)
    (hf : leftFlag l = false) :
    (l.subRawState (L-1)).total = 1 ∧
      Ready iid (subEffCol l false hex (L-1)).hasR (toOpen l pid_in t em_in hex) := by
  by_cases hw : Window l hex iid pid_in t em_in
  case neg =>
    obtain ⟨ht,hl⟩ := refineOpen X l hs hc hsm hex hU hcl h hf hw
    exact ⟨ht, Or.inl hl⟩
  obtain ⟨hn,hb,h0,hh,_⟩ := hw
  have hi := (Edge.restrict X.heid X.hspec (Or.inl hc)).1
  rw [hc] at hi
  have hcert := cert hi hh
  obtain ⟨hg,_,_,_,hf',_⟩ := leftDecode X l hs hsm hex (by omega) hb h0
  rw [quick,hf',Bool.and_eq_true] at hcert
  refine ⟨hb.2.1, Or.inr ⟨_,?_,hcert⟩⟩
  apply addGood (g := gl l hex (L-1)) (by rw [hf']; rfl)
  have hl : (ctrl l false hex 0 (L-1)).prev.hasL = (l.subRawState (L-1)).prev.hasL := by
    rw [l.subRawState_prev]; exact subEffCol_hasL_last l hex _
  have he : (if hex then subEffCol l false true (L-1) else l.subColState (L-1)) =
      subEffCol l false hex (L-1) := by cases hex <;> simp [subEffCol_false]
  have hg' : gl l hex (L-1) < s3_NG := lt_trans hg (by decide : s3_OFFR < s3_NG)
  have hlower := (terminalLowerL X l hs (by omega) hsm hex).2
  rw [s3_table,CertRuleFastV2.mkFixTableV2_poolAt hg'] at hlower
  unfold prepare op toOpen
  dsimp only
  rw [he,decide_eq_true (by omega : 2 ≤ L),hf',hl]
  apply liftLower (fun h => openMono h) hlower
  exact assocRefl _

theorem gate5 {i : ℕ} {s : Bool} {P : List DP6} (ht : five s P (init i) = true)
    (c : V10ColState) (l r a b h : Bool) (hc : c ≠ .st3)
    (ha : a = true → s = true) (hb : b = true → c.hasL = true)
    (hh : h = true → l = true ∧ r = true ∧ a = true ∧ b = true) :
    poolLeBool DP10.leBool ((s3_table i).poolAt (initialR 1 2 c))
      (poolBridgeMid5ToRun s c.hasL l r a b
        (if h then 1 else ex l r a - (if b then 1 else 0)) c.qExt P) = true := by
  have ht1 := List.all_eq_true.mp ht c (colsMem hc)
  have ht2 := List.all_eq_true.mp (List.all_eq_true.mp ht1 l (bitsMem _)) r (bitsMem _)
  have ht3 := List.all_eq_true.mp (List.all_eq_true.mp ht2 a (bitsMem _)) b (bitsMem _)
  have h₁ : (a && !s) = false := by cases a; rfl; rw [ha rfl]; rfl
  have h₂ : (b && !c.hasL) = false := by cases b; rfl; rw [hb rfl]; rfl
  rw [h₁,h₂,Bool.false_or,Bool.false_or,Bool.and_eq_true] at ht3
  have hbound : initialR 1 2 c < s3_NG := by
    cases c <;> first | exact (hc rfl).elim | decide +kernel
  rw [s3_table,CertRuleFastV2.mkFixTableV2_poolAt hbound]
  cases h
  · exact ht3.1
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := hh rfl
    exact ht3.2
theorem bridgeReady (hs : cid ∈ S) (hL : 1 ≤ L) (hR : 1 ≤ R)
    (hsm' : x.subConc 0 (R+1) < 600*ddeg)
    (u : Plane) (hex : Bool)
    (hh : hex = true → (subEffCol l false true (L-1)).hasR = true ∧
       (subEffCol x true false 0).hasL = true)
    (hleft : Ready iid (subEffCol l false hex (L-1)).hasR (toOpen l pid_in t em_in hex)) :
    poolLeBool DP10.leBool ((s3_table iid).poolAt
      (initialR 1 2 (subEffCol x hex false 0)))
      (mid5 l x u hex (toOpen l pid_in t em_in hex)) = true := by
  classical
  rcases hleft with hleft | ⟨Q,hleft,_,htest⟩
  · exact bridge2 X l x hs hL hR hsm' u hex hh hleft
  obtain ⟨_,_,_,_,_,_,_,hbr,_⟩ := s3_edge_sound X.heid X.hspec (isS hs)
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
    rw [subEffCol_false] at htest hleft
    have h3 := x.sub_colState_ne_st3 hsm' 0
    have hb := gate5 htest (x.subColState 0) (decide (dist u (ivQ C r L) = 1))
      (decide (dist u (ivQ C r (L+1)) = 1)) sl sr false h3 hsl hsr (by simp)
    have hb0 := (hbr 1 2 _ (decide (dist u (ivQ C r L) = 1))
      (decide (dist u (ivQ C r (L+1)) = 1)) sl sr false _ le_rfl le_rfl
      (by decide) h3 hsl hsr (by simp)).2.2
    rw [qext h3] at hb0
    rw [subEffCol_false]
    exact liftLower (fun h => midMono h) hleft (joinBound hb0 hb)
  · obtain ⟨hl,hr⟩ := hh rfl
    have h3 := subEffCol_ne_st3 x hsm' true false 0
    rw [hl] at htest hleft
    have hb := gate5 htest _ true true true true true h3 (fun _ => rfl)
      (fun _ => hr) (fun _ => ⟨rfl,rfl,rfl,rfl⟩)
    have hb0 := (hbr 1 2 true true true true true true _ le_rfl le_rfl (by decide)
      h3 (fun _ => rfl) (fun _ => hr) (fun _ => ⟨rfl,hr,rfl,rfl,rfl,rfl⟩)).2.2
    rw [hr,qext h3] at hb0
    rw [hr] at hb
    exact liftLower (fun h => midMono h) hleft (joinBound hb0 hb)

theorem all353 (hs : cid ∈ S) (hL : 1 ≤ L) (hR : 1 ≤ R)
    (hD : intLen C r = L+R+2) {u : Plane}
    (d : M5CornerData C r L u) (hM5 : M5iSubCtx C r L R u l x)
    (hfam : IntervalNodeFamily C r .m5i)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (ht : (l.subRawState (L-1)).total + (x.subRawState (R-1)).total = 1)
    (hc : cid = 353) (h : 4 ≤ L ∧ L1TauAt C r) (hf : leftFlag l = false)
    (hr : (decide (3 ≤ R) && (x.subRawState (R-1)).rightFree R) = false)
    :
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
  obtain ⟨ha,hl⟩ := ready X l hs hc hsmallL hex hM5.2.2.1
    (fun _ => (geom5 hfam hL hR hD d).1) h hf
  rw [rightFlag_eq x hsmallR ht,ha] at hr
  rw [ha] at ht
  intro _
  exact rightPaths X x hs hR hsmallR hex 2 _ ht (by decide) (by decide)
    (bridgeReady X l x hs hL hR hsmallR u hex hp hl) (by omega) (by rw [hc,hr]; rfl)



theorem passFive (hs : cid ∈ S) (h : Arm5 C rr cid) (hc : cid = 353) :
    StepGoal C CertData.nodeGeom r0 rule t pid_in pid_out em_in em_out := by
  apply corner5 X hs h
  intro L R u l y lf rf hab
  obtain ⟨hL,hR,hD,d,hm,ht,hl,hr,_,_,_,hff,_⟩ := hab
  obtain ⟨hfl,hfr,hτ,_⟩ := hff (Or.inr (Or.inl hc))
  rw [leftFlag_eq] at hl
  refine all353 X l y hs hL hR hD d hm h.1 (selected X hs).1.1 ht hc (hτ.mp hc)
    (hl.symm.trans hfl) (hr.symm.trans hfr)
