module

public import Erdos1066.Lower19_72_OuterClassifyFine
public import Erdos1066.Lower19_72_OuterMntiM1Geom
public import Erdos1066.Lower19_72_OuterMntiPack
public import Erdos1066.Lower19_72_OuterV10CornerCompose
public import Erdos1066.Lower19_72_OuterV10Exec
public import Erdos1066.Lower19_72_OuterWinInv3

@[expose] public section

/-!
# Certificate-independent geometric classification (Part 1)

Exact 510-row (222-canon) lifted metadata is represented locally, with no dependency on any
certificate data module. The module provides:

- Unilateral M1 geometry, two-pass M1 allocation (`exists_v10_two_pass`, `emV9_two_reservation`),
  and assignment assembly (`exists_v10_outerAssignment_of_nonM1`).
- Section A: impossible length-two intervals (`intLen_ne_two`), universal hi-T lift realization
  (`realize_of_canon`, including the 505/509 flank-allocation split), sinks (`363`, `356`, `249`,
  `250`), and `triD1` (`0`).
- Section B: exact finite canonical lookup tables and verified metadata coherence for all 11
  non-M1 families (`cleanH0Canon`..`mntiCanon`, `s3HiCanon_meta`, `realize_of_hasMeta`).
- Section C: unconditional clean-strip localization (`v10_raw_interior_credit`), half-vertex
  `S3_hi_FF_1tau` certificates (`353`, `354`, `355`), and `|2` trace bridges (`V10H1Pipe2`,
  `V10Ch2AD2b`, `V10S3Pipe2Triple`).
- Section D: unified shifted and corner-gap sub-strip engine (`SubStripCtx`) with all five
  concrete constructors (`ofCleanWin`, `ofMid5Left`, `ofMid5Right`, `ofMntiLeft`, `ofMntiRight`).
- Section E (Part 1): sub-strip credit/age/corner concavity bridges (`m5i_subConc_sum_eq`,
  `mnti_subConc_sum_le`, `corner_s3_hi_r1tau_cert`, `isTwoBangStep_intCredit`), the structured
  uncovered-case predicate `SingleIntervalRefuted`, the complete 510-ID semantic predicate
  `NodeSemanticsV10` (with `S3HiSem` covering Case A `2!!` banking, Case B `m_anc` re-anchoring
  and disjoint `1tau`, and corners), and master family classifiers `classify_doubleEnd` and
  `classify_end` (`A5`, `Ant`, `m5e`, `mnte`).

To stay strictly below the 9,500-line module budget, the remaining `(tri4, tri4)` classifiers
(`classify_m5i`, `classify_mnti`, `classify_cleanStrip`) and final master assembly
(`exists_nonM1_v10_record`, `exists_v10_classification`, `exists_v10_outerAssignment`) are split
cleanly at this family boundary for a companion module `Lower19_72_OuterClassifyGeom2.lean`.
-/

namespace Erdos1066.Lower19_72.OuterClassifyGeom

open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace
open Erdos1066.Lower5_19.OuterStrip
open Erdos1066.Lower19_72.GeomBook
open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.OuterCertFast
open Erdos1066.Lower19_72.OuterModel
open Erdos1066.Lower19_72.OuterWindowBridge
open Erdos1066.Lower19_72.OuterWindowExec
open Erdos1066.Lower19_72.OuterWindowSound
open Erdos1066.Lower19_72.OuterChordCert
open Erdos1066.Lower19_72.OuterNodeSpec
open Erdos1066.Lower19_72.OuterDecomp
open Erdos1066.Lower19_72.OuterInterval
open Erdos1066.Lower19_72.OuterTurnBridge
open Erdos1066.Lower19_72.OuterPentagonCredits
open Erdos1066.Lower19_72.OuterCrossJunc
open Erdos1066.Lower19_72.OuterClassifyBase
open Erdos1066.Lower19_72.OuterClassifyFine
open Erdos1066.Lower19_72.OuterV6Classes
open Erdos1066.Lower19_72.OuterGeomDischarge
open Erdos1066.Lower19_72.OuterCleanRun
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterV10Geom
open Erdos1066.Lower19_72.OuterV10Exact
open Erdos1066.Lower19_72.OuterV10Traj
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.OuterM1Credits
open Erdos1066.Lower19_72.OuterLawA
open Erdos1066.Lower19_72.OuterMntiM1Geom
open Erdos1066.Lower19_72.OuterClose
open Erdos1066.Lower19_72.OuterStripGeo
open Erdos1066.Lower19_72.OuterColGeo
open Erdos1066.Lower19_72.OuterChord
open Erdos1066.Lower19_72.OuterCornerGeo
open Erdos1066.Lower19_72.GeomPentagon
open Erdos1066.Lower19_72.OuterExactOffset
open Erdos1066.Lower19_72.OuterIntraSep

/-! ## Exact lifted metadata -/

inductive V10FlankMeta where
  | none | plain
  | oneTau (cost : ℤ)
  | twoTau (cost : ℤ)
  | m1 (brkCost oneTauCost : ℤ)
  deriving DecidableEq, Repr

structure V10NodeMeta where
  geomId : ℕ
  canonId : ℕ
  leftAnc : ℕ
  rightAnc : ℕ
  isM1 : Bool
  isSink : Bool
  W_lo : ℤ
  hiT_delta : ℤ
  bLo : ℤ
  bHi : ℤ
  rhoL : ℤ
  rhoR : ℤ
  flL : V10FlankMeta
  flR : V10FlankMeta
  teLo : ℤ
  teHi : ℤ
  dMin : ℕ
  t0 : Bool
  tL : Bool
  hasT : Bool
  deriving DecidableEq, Repr

def V10NodeMeta.geom (m : V10NodeMeta) : GeomBlockSpec :=
  ⟨m.teLo, m.teHi, m.dMin, m.isM1, m.t0, m.tL, m.hasT, false⟩

/-- The original uncharged flank cost is `reserve - 600`. -/
def V10FlankMeta.tag : V10FlankMeta → FlankTagV9
  | .none => .none
  | .plain => .plain
  | .oneTau cost => .oneTau (600 + cost)
  | .twoTau cost => .twoTau (600 + cost)
  | .m1 brk tau => .m1 brk tau

/-- Rows are in lifted identifier order; the last row shares geometry and DP canon with 505. -/
def v10ExpectedRows : List V10NodeMeta := [
  ⟨0, 0, 1, 1, false, false, 600, 0, 0, 0, 0, 0, .none, .none, 0, 300, 1, true, true, false⟩,
  ⟨1, 0, 1, 1, false, false, 600, 300, 0, 300, 300, 300, .none, .none, 300, 600, 1, true, true, false⟩,
  ⟨2, 0, 1, 1, false, false, 600, 600, 0, 600, 600, 600, .none, .none, 600, 900, 1, true, true, false⟩,
  ⟨3, 3, 1, 1, false, false, 600, 0, 0, 0, 0, 0, .plain, .plain, 0, 300, 7, true, true, true⟩,
  ⟨4, 3, 1, 1, false, false, 600, 300, 0, 300, 300, 300, .plain, .plain, 300, 600, 7, true, true, true⟩,
  ⟨5, 3, 1, 1, false, false, 600, 600, 0, 600, 600, 600, .plain, .plain, 600, 900, 7, true, true, true⟩,
  ⟨6, 6, 1, 1, false, false, 600, 0, 0, 0, 0, 0, .plain, .plain, 0, 300, 8, true, true, true⟩,
  ⟨7, 6, 1, 1, false, false, 600, 300, 0, 300, 300, 300, .plain, .plain, 300, 600, 8, true, true, true⟩,
  ⟨8, 6, 1, 1, false, false, 600, 600, 0, 600, 600, 600, .plain, .plain, 600, 900, 8, true, true, true⟩,
  ⟨9, 9, 1, 1, false, false, 600, 0, 0, 0, 0, 0, .plain, .plain, 0, 300, 9, true, true, true⟩,
  ⟨10, 9, 1, 1, false, false, 600, 300, 0, 300, 300, 300, .plain, .plain, 300, 600, 9, true, true, true⟩,
  ⟨11, 9, 1, 1, false, false, 600, 600, 0, 600, 600, 600, .plain, .plain, 600, 900, 9, true, true, true⟩,
  ⟨12, 12, 1, 1, false, false, 600, 0, 0, 0, 0, 0, .plain, .plain, 0, 300, 15, true, true, true⟩,
  ⟨13, 12, 1, 1, false, false, 600, 300, 0, 300, 300, 300, .plain, .plain, 300, 600, 15, true, true, true⟩,
  ⟨14, 12, 1, 1, false, false, 600, 600, 0, 600, 600, 600, .plain, .plain, 600, 900, 15, true, true, true⟩,
  ⟨15, 15, 1, 1, false, false, 300, 0, 0, 0, 0, 0, .none, .none, 300, 600, 7, true, true, true⟩,
  ⟨16, 15, 1, 1, false, false, 300, 300, 0, 300, 300, 300, .none, .none, 600, 900, 7, true, true, true⟩,
  ⟨17, 17, 1, 1, false, false, 265, 0, 0, 0, 0, 0, .none, .plain, 335, 600, 7, true, true, true⟩,
  ⟨18, 17, 1, 1, false, false, 265, 265, 0, 265, 265, 265, .none, .plain, 600, 900, 7, true, true, true⟩,
  ⟨19, 19, 1, 1, false, false, 300, 0, 0, 0, 0, 0, .none, .plain, 300, 600, 7, true, true, true⟩,
  ⟨20, 19, 1, 1, false, false, 300, 300, 0, 300, 300, 300, .none, .plain, 600, 900, 7, true, true, true⟩,
  ⟨21, 21, 1, 1, false, false, 265, 0, 0, 0, 0, 0, (.oneTau (-265)), .plain, 335, 400, 7, true, true, true⟩,
  ⟨22, 21, 1, 1, false, false, 265, 65, 0, 65, 65, 65, (.oneTau (-265)), .plain, 400, 600, 7, true, true, true⟩,
  ⟨23, 21, 1, 1, false, false, 265, 265, 0, 265, 265, 265, (.oneTau (-265)), .plain, 600, 900, 7, true, true, true⟩,
  ⟨24, 24, 1, 1, false, false, 265, 0, 0, 0, 0, 0, .plain, .none, 335, 600, 7, true, true, true⟩,
  ⟨25, 24, 1, 1, false, false, 265, 265, 0, 265, 265, 265, .plain, .none, 600, 900, 7, true, true, true⟩,
  ⟨26, 26, 1, 1, false, false, 300, 0, 0, 0, 0, 0, .plain, .none, 300, 600, 7, true, true, true⟩,
  ⟨27, 26, 1, 1, false, false, 300, 300, 0, 300, 300, 300, .plain, .none, 600, 900, 7, true, true, true⟩,
  ⟨28, 28, 1, 1, false, false, 265, 0, 0, 0, 0, 0, .plain, (.oneTau (-265)), 335, 400, 7, true, true, true⟩,
  ⟨29, 28, 1, 1, false, false, 265, 65, 0, 65, 65, 65, .plain, (.oneTau (-265)), 400, 600, 7, true, true, true⟩,
  ⟨30, 28, 1, 1, false, false, 265, 265, 0, 265, 265, 265, .plain, (.oneTau (-265)), 600, 900, 7, true, true, true⟩,
  ⟨31, 31, 1, 1, false, false, 300, 0, 0, 0, 0, 0, .none, .none, 300, 600, 8, true, true, true⟩,
  ⟨32, 31, 1, 1, false, false, 300, 300, 0, 300, 300, 300, .none, .none, 600, 900, 8, true, true, true⟩,
  ⟨33, 33, 1, 1, false, false, 265, 0, 0, 0, 0, 0, .plain, .plain, 335, 600, 8, true, true, true⟩,
  ⟨34, 33, 1, 1, false, false, 265, 265, 0, 265, 265, 265, .plain, .plain, 600, 900, 8, true, true, true⟩,
  ⟨35, 35, 1, 1, false, false, 265, 0, 0, 0, 0, 0, .none, .plain, 335, 600, 8, true, true, true⟩,
  ⟨36, 35, 1, 1, false, false, 265, 265, 0, 265, 265, 265, .none, .plain, 600, 900, 8, true, true, true⟩,
  ⟨37, 37, 1, 1, false, false, 300, 0, 0, 0, 0, 0, .none, .plain, 300, 600, 8, true, true, true⟩,
  ⟨38, 37, 1, 1, false, false, 300, 300, 0, 300, 300, 300, .none, .plain, 600, 900, 8, true, true, true⟩,
  ⟨39, 39, 1, 1, false, false, 265, 0, 0, 0, 0, 0, (.oneTau (-265)), .plain, 335, 600, 8, true, true, true⟩,
  ⟨40, 39, 1, 1, false, false, 265, 265, 0, 265, 265, 265, (.oneTau (-265)), .plain, 600, 900, 8, true, true, true⟩,
  ⟨41, 41, 1, 1, false, false, 265, 0, 0, 0, 0, 0, .plain, .none, 335, 600, 8, true, true, true⟩,
  ⟨42, 41, 1, 1, false, false, 265, 265, 0, 265, 265, 265, .plain, .none, 600, 900, 8, true, true, true⟩,
  ⟨43, 43, 1, 1, false, false, 300, 0, 0, 0, 0, 0, .plain, .none, 300, 600, 8, true, true, true⟩,
  ⟨44, 43, 1, 1, false, false, 300, 300, 0, 300, 300, 300, .plain, .none, 600, 900, 8, true, true, true⟩,
  ⟨45, 45, 1, 1, false, false, 265, 0, 0, 0, 0, 0, .plain, (.oneTau (-265)), 335, 600, 8, true, true, true⟩,
  ⟨46, 45, 1, 1, false, false, 265, 265, 0, 265, 265, 265, .plain, (.oneTau (-265)), 600, 900, 8, true, true, true⟩,
  ⟨47, 47, 1, 1, false, false, 300, 0, 0, 0, 0, 0, .none, .none, 300, 600, 9, true, true, true⟩,
  ⟨48, 47, 1, 1, false, false, 300, 300, 0, 300, 300, 300, .none, .none, 600, 900, 9, true, true, true⟩,
  ⟨49, 49, 1, 1, false, false, 265, 0, 0, 0, 0, 0, .plain, .plain, 335, 600, 9, true, true, true⟩,
  ⟨50, 49, 1, 1, false, false, 265, 265, 0, 265, 265, 265, .plain, .plain, 600, 900, 9, true, true, true⟩,
  ⟨51, 51, 1, 1, false, false, 265, 0, 0, 0, 0, 0, .none, .plain, 335, 600, 9, true, true, true⟩,
  ⟨52, 51, 1, 1, false, false, 265, 265, 0, 265, 265, 265, .none, .plain, 600, 900, 9, true, true, true⟩,
  ⟨53, 53, 1, 1, false, false, 300, 0, 0, 0, 0, 0, .none, .plain, 300, 600, 9, true, true, true⟩,
  ⟨54, 53, 1, 1, false, false, 300, 300, 0, 300, 300, 300, .none, .plain, 600, 900, 9, true, true, true⟩,
  ⟨55, 55, 1, 1, false, false, 265, 0, 0, 0, 0, 0, (.oneTau (-265)), .plain, 335, 400, 9, true, true, true⟩,
  ⟨56, 55, 1, 1, false, false, 265, 65, 0, 65, 65, 65, (.oneTau (-265)), .plain, 400, 600, 9, true, true, true⟩,
  ⟨57, 55, 1, 1, false, false, 265, 265, 0, 265, 265, 265, (.oneTau (-265)), .plain, 600, 900, 9, true, true, true⟩,
  ⟨58, 58, 1, 1, false, false, 265, 0, 0, 0, 0, 0, .plain, .none, 335, 600, 9, true, true, true⟩,
  ⟨59, 58, 1, 1, false, false, 265, 265, 0, 265, 265, 265, .plain, .none, 600, 900, 9, true, true, true⟩,
  ⟨60, 60, 1, 1, false, false, 300, 0, 0, 0, 0, 0, .plain, .none, 300, 600, 9, true, true, true⟩,
  ⟨61, 60, 1, 1, false, false, 300, 300, 0, 300, 300, 300, .plain, .none, 600, 900, 9, true, true, true⟩,
  ⟨62, 62, 1, 1, false, false, 265, 0, 0, 0, 0, 0, .plain, (.oneTau (-265)), 335, 400, 9, true, true, true⟩,
  ⟨63, 62, 1, 1, false, false, 265, 65, 0, 65, 65, 65, .plain, (.oneTau (-265)), 400, 600, 9, true, true, true⟩,
  ⟨64, 62, 1, 1, false, false, 265, 265, 0, 265, 265, 265, .plain, (.oneTau (-265)), 600, 900, 9, true, true, true⟩,
  ⟨65, 65, 1, 1, false, false, 265, 0, 0, 0, 0, 0, .plain, .plain, 335, 600, 10, true, true, true⟩,
  ⟨66, 65, 1, 1, false, false, 265, 265, 0, 265, 265, 265, .plain, .plain, 600, 900, 10, true, true, true⟩,
  ⟨67, 67, 1, 1, false, false, 265, 0, 0, 0, 0, 0, .plain, .plain, 335, 600, 13, true, true, true⟩,
  ⟨68, 67, 1, 1, false, false, 265, 265, 0, 265, 265, 265, .plain, .plain, 600, 900, 13, true, true, true⟩,
  ⟨69, 69, 1, 1, false, false, 300, 0, 0, 0, 0, 0, .none, .none, 300, 600, 15, true, true, true⟩,
  ⟨70, 69, 1, 1, false, false, 300, 300, 0, 300, 300, 300, .none, .none, 600, 900, 15, true, true, true⟩,
  ⟨71, 71, 1, 1, false, false, 265, 0, 0, 0, 0, 0, .plain, .plain, 335, 600, 15, true, true, true⟩,
  ⟨72, 71, 1, 1, false, false, 265, 265, 0, 265, 265, 265, .plain, .plain, 600, 900, 15, true, true, true⟩,
  ⟨73, 73, 1, 1, false, false, 300, 0, 0, 0, 0, 0, .plain, .plain, 300, 600, 15, true, true, true⟩,
  ⟨74, 73, 1, 1, false, false, 300, 300, 0, 300, 300, 300, .plain, .plain, 600, 900, 15, true, true, true⟩,
  ⟨75, 75, 1, 1, false, false, 265, 0, 0, 0, 0, 0, .none, .plain, 335, 600, 15, true, true, true⟩,
  ⟨76, 75, 1, 1, false, false, 265, 265, 0, 265, 265, 265, .none, .plain, 600, 900, 15, true, true, true⟩,
  ⟨77, 77, 1, 1, false, false, 300, 0, 0, 0, 0, 0, .none, .plain, 300, 600, 15, true, true, true⟩,
  ⟨78, 77, 1, 1, false, false, 300, 300, 0, 300, 300, 300, .none, .plain, 600, 900, 15, true, true, true⟩,
  ⟨79, 79, 1, 1, false, false, 265, 0, 0, 0, 0, 0, (.oneTau (-265)), .plain, 335, 600, 15, true, true, true⟩,
  ⟨80, 79, 1, 1, false, false, 265, 265, 0, 265, 265, 265, (.oneTau (-265)), .plain, 600, 900, 15, true, true, true⟩,
  ⟨81, 81, 1, 1, false, false, 265, 0, 0, 0, 0, 0, .plain, .none, 335, 600, 15, true, true, true⟩,
  ⟨82, 81, 1, 1, false, false, 265, 265, 0, 265, 265, 265, .plain, .none, 600, 900, 15, true, true, true⟩,
  ⟨83, 83, 1, 1, false, false, 300, 0, 0, 0, 0, 0, .plain, .none, 300, 600, 15, true, true, true⟩,
  ⟨84, 83, 1, 1, false, false, 300, 300, 0, 300, 300, 300, .plain, .none, 600, 900, 15, true, true, true⟩,
  ⟨85, 85, 1, 1, false, false, 265, 0, 0, 0, 0, 0, .plain, (.oneTau (-265)), 335, 600, 15, true, true, true⟩,
  ⟨86, 85, 1, 1, false, false, 265, 265, 0, 265, 265, 265, .plain, (.oneTau (-265)), 600, 900, 15, true, true, true⟩,
  ⟨87, 87, 1, 1, false, false, 265, 0, 0, 0, 0, 0, .plain, .plain, 335, 600, 16, true, true, true⟩,
  ⟨88, 87, 1, 1, false, false, 265, 265, 0, 265, 265, 265, .plain, .plain, 600, 900, 16, true, true, true⟩,
  ⟨89, 89, 1, 1, false, false, 300, 0, 0, 0, 0, 0, .plain, .plain, 300, 600, 16, true, true, true⟩,
  ⟨90, 89, 1, 1, false, false, 300, 300, 0, 300, 300, 300, .plain, .plain, 600, 900, 16, true, true, true⟩,
  ⟨91, 91, 1, 1, false, false, 265, 0, 0, 0, 0, 0, .plain, .plain, 335, 600, 11, true, true, true⟩,
  ⟨92, 91, 1, 1, false, false, 265, 265, 0, 265, 265, 265, .plain, .plain, 600, 900, 11, true, true, true⟩,
  ⟨93, 93, 1, 1, false, false, 300, 0, 0, 0, 0, 0, .plain, .plain, 300, 600, 17, true, true, true⟩,
  ⟨94, 93, 1, 1, false, false, 300, 300, 0, 300, 300, 300, .plain, .plain, 600, 900, 17, true, true, true⟩,
  ⟨95, 95, 2, 2, true, false, (-300), 0, 0, 0, 0, 0, (.m1 0 0), (.m1 0 0), 900, 1200, 1, false, false, false⟩,
  ⟨96, 95, 2, 2, true, false, (-600), 0, 0, 0, 0, 0, (.m1 0 0), (.m1 0 0), 1200, 1500, 1, false, false, false⟩,
  ⟨97, 97, 0, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .none, 600, 900, 3, true, true, true⟩,
  ⟨98, 97, 0, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .none, 900, 1200, 3, true, true, true⟩,
  ⟨99, 97, 0, 1, false, false, 0, 600, 0, 600, 600, 600, .none, .none, 1200, 1500, 3, true, true, true⟩,
  ⟨100, 100, 0, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .plain, 600, 900, 7, true, true, true⟩,
  ⟨101, 100, 0, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .plain, 900, 1200, 7, true, true, true⟩,
  ⟨102, 100, 0, 1, false, false, 0, 600, 0, 600, 600, 600, .none, .plain, 1200, 1500, 7, true, true, true⟩,
  ⟨103, 103, 0, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .plain, 600, 900, 8, true, true, true⟩,
  ⟨104, 103, 0, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .plain, 900, 1200, 8, true, true, true⟩,
  ⟨105, 103, 0, 1, false, false, 0, 600, 0, 600, 600, 600, .none, .plain, 1200, 1500, 8, true, true, true⟩,
  ⟨106, 106, 0, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .none, 600, 900, 3, false, true, true⟩,
  ⟨107, 106, 0, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .none, 900, 1200, 3, false, true, true⟩,
  ⟨108, 106, 0, 1, false, false, 0, 600, 0, 600, 600, 600, .none, .none, 1200, 1500, 3, false, true, true⟩,
  ⟨109, 109, 0, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .plain, 600, 900, 7, false, true, true⟩,
  ⟨110, 109, 0, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .plain, 900, 1200, 7, false, true, true⟩,
  ⟨111, 109, 0, 1, false, false, 0, 600, 0, 600, 600, 600, .none, .plain, 1200, 1500, 7, false, true, true⟩,
  ⟨112, 112, 0, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .plain, 600, 900, 9, false, true, true⟩,
  ⟨113, 112, 0, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .plain, 900, 1200, 9, false, true, true⟩,
  ⟨114, 112, 0, 1, false, false, 0, 600, 0, 600, 600, 600, .none, .plain, 1200, 1500, 9, false, true, true⟩,
  ⟨115, 115, 0, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .plain, 600, 900, 8, false, true, true⟩,
  ⟨116, 115, 0, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .plain, 900, 1200, 8, false, true, true⟩,
  ⟨117, 115, 0, 1, false, false, 0, 600, 0, 600, 600, 600, .none, .plain, 1200, 1500, 8, false, true, true⟩,
  ⟨118, 118, 0, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .plain, 600, 900, 10, false, true, true⟩,
  ⟨119, 118, 0, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .plain, 900, 1200, 10, false, true, true⟩,
  ⟨120, 118, 0, 1, false, false, 0, 600, 0, 600, 600, 600, .none, .plain, 1200, 1500, 10, false, true, true⟩,
  ⟨121, 121, 1, 0, false, false, 0, 0, 0, 0, 0, 0, .none, .none, 600, 900, 3, true, true, true⟩,
  ⟨122, 121, 1, 0, false, false, 0, 300, 0, 300, 300, 300, .none, .none, 900, 1200, 3, true, true, true⟩,
  ⟨123, 121, 1, 0, false, false, 0, 600, 0, 600, 600, 600, .none, .none, 1200, 1500, 3, true, true, true⟩,
  ⟨124, 124, 1, 0, false, false, 0, 0, 0, 0, 0, 0, .plain, .none, 600, 900, 7, true, true, true⟩,
  ⟨125, 124, 1, 0, false, false, 0, 300, 0, 300, 300, 300, .plain, .none, 900, 1200, 7, true, true, true⟩,
  ⟨126, 124, 1, 0, false, false, 0, 600, 0, 600, 600, 600, .plain, .none, 1200, 1500, 7, true, true, true⟩,
  ⟨127, 127, 1, 0, false, false, 0, 0, 0, 0, 0, 0, .plain, .none, 600, 900, 8, true, true, true⟩,
  ⟨128, 127, 1, 0, false, false, 0, 300, 0, 300, 300, 300, .plain, .none, 900, 1200, 8, true, true, true⟩,
  ⟨129, 127, 1, 0, false, false, 0, 600, 0, 600, 600, 600, .plain, .none, 1200, 1500, 8, true, true, true⟩,
  ⟨130, 130, 1, 0, false, false, 0, 0, 0, 0, 0, 0, .none, .none, 600, 900, 3, true, false, true⟩,
  ⟨131, 130, 1, 0, false, false, 0, 300, 0, 300, 300, 300, .none, .none, 900, 1200, 3, true, false, true⟩,
  ⟨132, 130, 1, 0, false, false, 0, 600, 0, 600, 600, 600, .none, .none, 1200, 1500, 3, true, false, true⟩,
  ⟨133, 133, 1, 0, false, false, 0, 0, 0, 0, 0, 0, .plain, .none, 600, 900, 7, true, false, true⟩,
  ⟨134, 133, 1, 0, false, false, 0, 300, 0, 300, 300, 300, .plain, .none, 900, 1200, 7, true, false, true⟩,
  ⟨135, 133, 1, 0, false, false, 0, 600, 0, 600, 600, 600, .plain, .none, 1200, 1500, 7, true, false, true⟩,
  ⟨136, 136, 1, 0, false, false, 0, 0, 0, 0, 0, 0, .plain, .none, 600, 900, 9, true, false, true⟩,
  ⟨137, 136, 1, 0, false, false, 0, 300, 0, 300, 300, 300, .plain, .none, 900, 1200, 9, true, false, true⟩,
  ⟨138, 136, 1, 0, false, false, 0, 600, 0, 600, 600, 600, .plain, .none, 1200, 1500, 9, true, false, true⟩,
  ⟨139, 139, 1, 0, false, false, 0, 0, 0, 0, 0, 0, .plain, .none, 600, 900, 8, true, false, true⟩,
  ⟨140, 139, 1, 0, false, false, 0, 300, 0, 300, 300, 300, .plain, .none, 900, 1200, 8, true, false, true⟩,
  ⟨141, 139, 1, 0, false, false, 0, 600, 0, 600, 600, 600, .plain, .none, 1200, 1500, 8, true, false, true⟩,
  ⟨142, 142, 1, 0, false, false, 0, 0, 0, 0, 0, 0, .plain, .none, 600, 900, 10, true, false, true⟩,
  ⟨143, 142, 1, 0, false, false, 0, 300, 0, 300, 300, 300, .plain, .none, 900, 1200, 10, true, false, true⟩,
  ⟨144, 142, 1, 0, false, false, 0, 600, 0, 600, 600, 600, .plain, .none, 1200, 1500, 10, true, false, true⟩,
  ⟨145, 145, 0, 1, false, false, (-300), 0, 0, 0, 0, 0, .none, .none, 900, 1200, 7, true, true, true⟩,
  ⟨146, 145, 0, 1, false, false, (-300), 300, 0, 300, 300, 300, .none, .none, 1200, 1500, 7, true, true, true⟩,
  ⟨147, 147, 0, 1, false, false, (-300), 0, 0, 0, 0, 0, .none, .none, 900, 1200, 8, true, true, true⟩,
  ⟨148, 147, 0, 1, false, false, (-300), 300, 0, 300, 300, 300, .none, .none, 1200, 1500, 8, true, true, true⟩,
  ⟨149, 149, 0, 1, false, false, (-335), 0, 0, 0, 0, 0, .none, (.twoTau (-265)), 935, 1200, 7, true, true, true⟩,
  ⟨150, 149, 0, 1, false, false, (-335), 265, 0, 265, 265, 265, .none, (.twoTau (-265)), 1200, 1500, 7, true, true, true⟩,
  ⟨151, 151, 0, 1, false, false, (-300), 0, 0, 0, 0, 0, .none, (.twoTau (-300)), 900, 1200, 7, true, true, true⟩,
  ⟨152, 151, 0, 1, false, false, (-300), 300, 0, 300, 300, 300, .none, (.twoTau (-300)), 1200, 1500, 7, true, true, true⟩,
  ⟨153, 153, 0, 1, false, false, (-335), 0, 0, 0, 0, 0, .none, .plain, 935, 1200, 7, true, true, true⟩,
  ⟨154, 153, 0, 1, false, false, (-335), 265, 0, 265, 265, 265, .none, .plain, 1200, 1500, 7, true, true, true⟩,
  ⟨155, 155, 0, 1, false, false, (-300), 0, 0, 0, 0, 0, .none, .plain, 900, 1200, 9, true, true, true⟩,
  ⟨156, 155, 0, 1, false, false, (-300), 300, 0, 300, 300, 300, .none, .plain, 1200, 1500, 9, true, true, true⟩,
  ⟨157, 157, 0, 1, false, false, (-300), 0, 0, 0, 0, 0, .none, .none, 900, 1200, 3, true, true, true⟩,
  ⟨158, 157, 0, 1, false, false, (-300), 300, 0, 300, 300, 300, .none, .none, 1200, 1500, 3, true, true, true⟩,
  ⟨159, 159, 0, 1, false, false, (-300), 0, 0, 0, 0, 0, .none, .none, 900, 1200, 7, false, true, true⟩,
  ⟨160, 159, 0, 1, false, false, (-300), 300, 0, 300, 300, 300, .none, .none, 1200, 1500, 7, false, true, true⟩,
  ⟨161, 161, 0, 1, false, false, (-300), 0, 0, 0, 0, 0, .none, .none, 900, 1200, 9, false, true, true⟩,
  ⟨162, 161, 0, 1, false, false, (-300), 300, 0, 300, 300, 300, .none, .none, 1200, 1500, 9, false, true, true⟩,
  ⟨163, 163, 0, 1, false, false, (-300), 0, 0, 0, 0, 0, .none, .none, 900, 1200, 8, false, true, true⟩,
  ⟨164, 163, 0, 1, false, false, (-300), 300, 0, 300, 300, 300, .none, .none, 1200, 1500, 8, false, true, true⟩,
  ⟨165, 165, 0, 1, false, false, (-300), 0, 0, 0, 0, 0, .none, .none, 900, 1200, 10, false, true, true⟩,
  ⟨166, 165, 0, 1, false, false, (-300), 300, 0, 300, 300, 300, .none, .none, 1200, 1500, 10, false, true, true⟩,
  ⟨167, 167, 0, 1, false, false, (-335), 0, 0, 0, 0, 0, .none, (.twoTau (-265)), 935, 1200, 7, false, true, true⟩,
  ⟨168, 167, 0, 1, false, false, (-335), 265, 0, 265, 265, 265, .none, (.twoTau (-265)), 1200, 1500, 7, false, true, true⟩,
  ⟨169, 169, 0, 1, false, false, (-300), 0, 0, 0, 0, 0, .none, (.twoTau (-300)), 900, 1200, 7, false, true, true⟩,
  ⟨170, 169, 0, 1, false, false, (-300), 300, 0, 300, 300, 300, .none, (.twoTau (-300)), 1200, 1500, 7, false, true, true⟩,
  ⟨171, 171, 0, 1, false, false, (-335), 0, 0, 0, 0, 0, .none, (.twoTau (-265)), 935, 1200, 9, false, true, true⟩,
  ⟨172, 171, 0, 1, false, false, (-335), 265, 0, 265, 265, 265, .none, (.twoTau (-265)), 1200, 1500, 9, false, true, true⟩,
  ⟨173, 173, 0, 1, false, false, (-300), 0, 0, 0, 0, 0, .none, (.twoTau (-300)), 900, 1200, 9, false, true, true⟩,
  ⟨174, 173, 0, 1, false, false, (-300), 300, 0, 300, 300, 300, .none, (.twoTau (-300)), 1200, 1500, 9, false, true, true⟩,
  ⟨175, 175, 0, 1, false, false, (-335), 0, 0, 0, 0, 0, .none, .plain, 935, 1200, 7, false, true, true⟩,
  ⟨176, 175, 0, 1, false, false, (-335), 265, 0, 265, 265, 265, .none, .plain, 1200, 1500, 7, false, true, true⟩,
  ⟨177, 177, 0, 1, false, false, (-300), 0, 0, 0, 0, 0, .none, .plain, 900, 1200, 9, false, true, true⟩,
  ⟨178, 177, 0, 1, false, false, (-300), 300, 0, 300, 300, 300, .none, .plain, 1200, 1500, 9, false, true, true⟩,
  ⟨179, 179, 0, 1, false, false, (-335), 0, 0, 0, 0, 0, .none, .plain, 935, 1200, 10, false, true, true⟩,
  ⟨180, 179, 0, 1, false, false, (-335), 265, 0, 265, 265, 265, .none, .plain, 1200, 1500, 10, false, true, true⟩,
  ⟨181, 181, 0, 1, false, false, (-300), 0, 0, 0, 0, 0, .none, .plain, 900, 1200, 10, false, true, true⟩,
  ⟨182, 181, 0, 1, false, false, (-300), 300, 0, 300, 300, 300, .none, .plain, 1200, 1500, 10, false, true, true⟩,
  ⟨183, 183, 0, 1, false, false, (-335), 0, 0, 0, 0, 0, .none, .plain, 935, 1200, 19, false, true, true⟩,
  ⟨184, 183, 0, 1, false, false, (-335), 265, 0, 265, 265, 265, .none, .plain, 1200, 1500, 19, false, true, true⟩,
  ⟨185, 185, 0, 1, false, false, (-300), 0, 0, 0, 0, 0, .none, .plain, 900, 1200, 19, false, true, true⟩,
  ⟨186, 185, 0, 1, false, false, (-300), 300, 0, 300, 300, 300, .none, .plain, 1200, 1500, 19, false, true, true⟩,
  ⟨187, 187, 0, 1, false, false, (-300), 0, 0, 0, 0, 0, .none, .none, 900, 1200, 23, false, true, true⟩,
  ⟨188, 187, 0, 1, false, false, (-300), 300, 0, 300, 300, 300, .none, .none, 1200, 1500, 23, false, true, true⟩,
  ⟨189, 189, 0, 1, false, false, (-300), 0, 0, 0, 0, 0, .none, .none, 900, 1200, 3, false, true, true⟩,
  ⟨190, 189, 0, 1, false, false, (-300), 300, 0, 300, 300, 300, .none, .none, 1200, 1500, 3, false, true, true⟩,
  ⟨191, 191, 1, 0, false, false, (-300), 0, 0, 0, 0, 0, .none, .none, 900, 1200, 7, true, true, true⟩,
  ⟨192, 191, 1, 0, false, false, (-300), 300, 0, 300, 300, 300, .none, .none, 1200, 1500, 7, true, true, true⟩,
  ⟨193, 193, 1, 0, false, false, (-300), 0, 0, 0, 0, 0, .none, .none, 900, 1200, 8, true, true, true⟩,
  ⟨194, 193, 1, 0, false, false, (-300), 300, 0, 300, 300, 300, .none, .none, 1200, 1500, 8, true, true, true⟩,
  ⟨195, 195, 1, 0, false, false, (-335), 0, 0, 0, 0, 0, (.twoTau (-265)), .none, 935, 1200, 7, true, true, true⟩,
  ⟨196, 195, 1, 0, false, false, (-335), 265, 0, 265, 265, 265, (.twoTau (-265)), .none, 1200, 1500, 7, true, true, true⟩,
  ⟨197, 197, 1, 0, false, false, (-300), 0, 0, 0, 0, 0, (.twoTau (-300)), .none, 900, 1200, 7, true, true, true⟩,
  ⟨198, 197, 1, 0, false, false, (-300), 300, 0, 300, 300, 300, (.twoTau (-300)), .none, 1200, 1500, 7, true, true, true⟩,
  ⟨199, 199, 1, 0, false, false, (-335), 0, 0, 0, 0, 0, .plain, .none, 935, 1200, 7, true, true, true⟩,
  ⟨200, 199, 1, 0, false, false, (-335), 265, 0, 265, 265, 265, .plain, .none, 1200, 1500, 7, true, true, true⟩,
  ⟨201, 201, 1, 0, false, false, (-300), 0, 0, 0, 0, 0, .plain, .none, 900, 1200, 9, true, true, true⟩,
  ⟨202, 201, 1, 0, false, false, (-300), 300, 0, 300, 300, 300, .plain, .none, 1200, 1500, 9, true, true, true⟩,
  ⟨203, 203, 1, 0, false, false, (-300), 0, 0, 0, 0, 0, .none, .none, 900, 1200, 3, true, true, true⟩,
  ⟨204, 203, 1, 0, false, false, (-300), 300, 0, 300, 300, 300, .none, .none, 1200, 1500, 3, true, true, true⟩,
  ⟨205, 205, 1, 0, false, false, (-300), 0, 0, 0, 0, 0, .none, .none, 900, 1200, 7, true, false, true⟩,
  ⟨206, 205, 1, 0, false, false, (-300), 300, 0, 300, 300, 300, .none, .none, 1200, 1500, 7, true, false, true⟩,
  ⟨207, 207, 1, 0, false, false, (-300), 0, 0, 0, 0, 0, .none, .none, 900, 1200, 9, true, false, true⟩,
  ⟨208, 207, 1, 0, false, false, (-300), 300, 0, 300, 300, 300, .none, .none, 1200, 1500, 9, true, false, true⟩,
  ⟨209, 209, 1, 0, false, false, (-300), 0, 0, 0, 0, 0, .none, .none, 900, 1200, 8, true, false, true⟩,
  ⟨210, 209, 1, 0, false, false, (-300), 300, 0, 300, 300, 300, .none, .none, 1200, 1500, 8, true, false, true⟩,
  ⟨211, 211, 1, 0, false, false, (-300), 0, 0, 0, 0, 0, .none, .none, 900, 1200, 10, true, false, true⟩,
  ⟨212, 211, 1, 0, false, false, (-300), 300, 0, 300, 300, 300, .none, .none, 1200, 1500, 10, true, false, true⟩,
  ⟨213, 213, 1, 0, false, false, (-335), 0, 0, 0, 0, 0, (.twoTau (-265)), .none, 935, 1200, 7, true, false, true⟩,
  ⟨214, 213, 1, 0, false, false, (-335), 265, 0, 265, 265, 265, (.twoTau (-265)), .none, 1200, 1500, 7, true, false, true⟩,
  ⟨215, 215, 1, 0, false, false, (-300), 0, 0, 0, 0, 0, (.twoTau (-300)), .none, 900, 1200, 7, true, false, true⟩,
  ⟨216, 215, 1, 0, false, false, (-300), 300, 0, 300, 300, 300, (.twoTau (-300)), .none, 1200, 1500, 7, true, false, true⟩,
  ⟨217, 217, 1, 0, false, false, (-335), 0, 0, 0, 0, 0, (.twoTau (-265)), .none, 935, 1200, 9, true, false, true⟩,
  ⟨218, 217, 1, 0, false, false, (-335), 265, 0, 265, 265, 265, (.twoTau (-265)), .none, 1200, 1500, 9, true, false, true⟩,
  ⟨219, 219, 1, 0, false, false, (-300), 0, 0, 0, 0, 0, (.twoTau (-300)), .none, 900, 1200, 9, true, false, true⟩,
  ⟨220, 219, 1, 0, false, false, (-300), 300, 0, 300, 300, 300, (.twoTau (-300)), .none, 1200, 1500, 9, true, false, true⟩,
  ⟨221, 221, 1, 0, false, false, (-335), 0, 0, 0, 0, 0, .plain, .none, 935, 1200, 7, true, false, true⟩,
  ⟨222, 221, 1, 0, false, false, (-335), 265, 0, 265, 265, 265, .plain, .none, 1200, 1500, 7, true, false, true⟩,
  ⟨223, 223, 1, 0, false, false, (-300), 0, 0, 0, 0, 0, .plain, .none, 900, 1200, 9, true, false, true⟩,
  ⟨224, 223, 1, 0, false, false, (-300), 300, 0, 300, 300, 300, .plain, .none, 1200, 1500, 9, true, false, true⟩,
  ⟨225, 225, 1, 0, false, false, (-335), 0, 0, 0, 0, 0, .plain, .none, 935, 1200, 10, true, false, true⟩,
  ⟨226, 225, 1, 0, false, false, (-335), 265, 0, 265, 265, 265, .plain, .none, 1200, 1500, 10, true, false, true⟩,
  ⟨227, 227, 1, 0, false, false, (-300), 0, 0, 0, 0, 0, .plain, .none, 900, 1200, 10, true, false, true⟩,
  ⟨228, 227, 1, 0, false, false, (-300), 300, 0, 300, 300, 300, .plain, .none, 1200, 1500, 10, true, false, true⟩,
  ⟨229, 229, 1, 0, false, false, (-335), 0, 0, 0, 0, 0, .plain, .none, 935, 1200, 19, true, false, true⟩,
  ⟨230, 229, 1, 0, false, false, (-335), 265, 0, 265, 265, 265, .plain, .none, 1200, 1500, 19, true, false, true⟩,
  ⟨231, 231, 1, 0, false, false, (-300), 0, 0, 0, 0, 0, .plain, .none, 900, 1200, 19, true, false, true⟩,
  ⟨232, 231, 1, 0, false, false, (-300), 300, 0, 300, 300, 300, .plain, .none, 1200, 1500, 19, true, false, true⟩,
  ⟨233, 233, 1, 0, false, false, (-300), 0, 0, 0, 0, 0, .none, .none, 900, 1200, 23, true, false, true⟩,
  ⟨234, 233, 1, 0, false, false, (-300), 300, 0, 300, 300, 300, .none, .none, 1200, 1500, 23, true, false, true⟩,
  ⟨235, 235, 1, 0, false, false, (-300), 0, 0, 0, 0, 0, .none, .none, 900, 1200, 3, true, false, true⟩,
  ⟨236, 235, 1, 0, false, false, (-300), 300, 0, 300, 300, 300, .none, .none, 1200, 1500, 3, true, false, true⟩,
  ⟨237, 237, 0, 0, false, false, (-600), 0, 0, 0, 0, 0, .none, .none, 1200, 1250, 2, true, true, true⟩,
  ⟨238, 237, 0, 0, false, false, (-600), 50, 0, 50, 50, 50, .none, .none, 1250, 1500, 2, true, true, true⟩,
  ⟨239, 239, 0, 0, false, false, (-600), 0, 0, 0, 0, 0, .none, .none, 1200, 1250, 6, true, false, true⟩,
  ⟨240, 239, 0, 0, false, false, (-600), 50, 0, 50, 50, 50, .none, .none, 1250, 1500, 6, true, false, true⟩,
  ⟨241, 241, 0, 0, false, false, (-600), 0, 0, 0, 0, 0, .none, .none, 1200, 1500, 2, true, false, true⟩,
  ⟨242, 242, 0, 0, false, false, (-600), 0, 0, 0, 0, 0, .none, .none, 1200, 1250, 6, false, true, true⟩,
  ⟨243, 242, 0, 0, false, false, (-600), 50, 0, 50, 50, 50, .none, .none, 1250, 1500, 6, false, true, true⟩,
  ⟨244, 244, 0, 0, false, false, (-600), 0, 0, 0, 0, 0, .none, .none, 1200, 1500, 2, false, true, true⟩,
  ⟨245, 245, 0, 0, false, false, (-600), 0, 0, 0, 0, 0, .none, .none, 1200, 1250, 6, false, false, true⟩,
  ⟨246, 245, 0, 0, false, false, (-600), 50, 0, 50, 50, 50, .none, .none, 1250, 1500, 6, false, false, true⟩,
  ⟨247, 247, 0, 0, false, false, (-600), 0, 0, 0, 0, 0, .none, .none, 1200, 1500, 7, false, false, true⟩,
  ⟨248, 248, 0, 0, false, false, (-600), 0, 0, 0, 0, 0, .none, .none, 1200, 1500, 2, false, false, true⟩,
  ⟨249, 249, 1, 0, false, true, (-600), 0, 0, 0, 0, 0, .none, .none, 1200, 1500, 1, true, false, true⟩,
  ⟨250, 250, 0, 1, false, true, (-600), 0, 0, 0, 0, 0, .none, .none, 1200, 1500, 1, false, true, true⟩,
  ⟨251, 251, 2, 2, true, false, 0, 0, 0, 0, 0, 0, (.m1 (-290) (-210)), (.m1 (-290) (-210)), 600, 660, 1, false, false, false⟩,
  ⟨252, 251, 2, 2, true, false, 0, 60, 0, 60, 60, 60, (.m1 (-290) (-210)), (.m1 (-290) (-210)), 660, 770, 1, false, false, false⟩,
  ⟨253, 253, 2, 2, true, false, (-170), 0, 0, 0, 0, 0, (.m1 (-140) (-60)), (.m1 (-140) (-60)), 770, 900, 1, false, false, false⟩,
  ⟨254, 254, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .none, 600, 900, 7, true, true, true⟩,
  ⟨255, 255, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .none, 600, 900, 3, true, true, true⟩,
  ⟨256, 256, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .plain, 600, 900, 7, true, true, true⟩,
  ⟨257, 257, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .plain, 600, 900, 9, true, true, true⟩,
  ⟨258, 258, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .plain, 600, 900, 8, true, true, true⟩,
  ⟨259, 259, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .plain, 600, 900, 10, true, true, true⟩,
  ⟨260, 260, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .none, 600, 900, 7, true, true, true⟩,
  ⟨261, 261, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .none, 600, 900, 9, true, true, true⟩,
  ⟨262, 262, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .none, 600, 900, 8, true, true, true⟩,
  ⟨263, 263, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .none, 600, 900, 10, true, true, true⟩,
  ⟨264, 264, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 750, 7, true, true, true⟩,
  ⟨265, 265, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 900, 11, true, true, true⟩,
  ⟨266, 266, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 900, 10, true, true, true⟩,
  ⟨267, 267, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 900, 10, true, true, true⟩,
  ⟨268, 268, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 900, 17, true, true, true⟩,
  ⟨269, 269, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .none, 600, 900, 7, true, true, true⟩,
  ⟨270, 270, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .none, 600, 900, 9, true, true, true⟩,
  ⟨271, 271, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .none, 600, 900, 11, true, true, true⟩,
  ⟨272, 272, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 750, 8, true, true, true⟩,
  ⟨273, 273, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 900, 11, true, true, true⟩,
  ⟨274, 274, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 900, 20, true, true, true⟩,
  ⟨275, 275, 1, 1, false, false, (-71), 0, 0, 0, 0, 0, .plain, .plain, 671, 900, 11, true, true, true⟩,
  ⟨276, 276, 1, 1, false, false, (-71), 0, 0, 0, 0, 0, .plain, .plain, 671, 900, 19, true, true, true⟩,
  ⟨277, 277, 1, 1, false, false, (-71), 0, 0, 0, 0, 0, .plain, .plain, 671, 900, 28, true, true, true⟩,
  ⟨278, 278, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .plain, 600, 900, 7, true, true, true⟩,
  ⟨279, 279, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .plain, 600, 900, 10, true, true, true⟩,
  ⟨280, 280, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .plain, 600, 900, 11, true, true, true⟩,
  ⟨281, 281, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .plain, 600, 900, 12, true, true, true⟩,
  ⟨282, 282, 1, 1, false, false, (-71), 0, 0, 0, 0, 0, .none, .plain, 671, 900, 9, true, true, true⟩,
  ⟨283, 283, 1, 1, false, false, (-71), 0, 0, 0, 0, 0, .none, .plain, 671, 900, 10, true, true, true⟩,
  ⟨284, 284, 1, 1, false, false, (-71), 0, 0, 0, 0, 0, .none, .plain, 671, 900, 11, true, true, true⟩,
  ⟨285, 285, 1, 1, false, false, (-71), 0, 0, 0, 0, 0, .none, .plain, 671, 900, 19, true, true, true⟩,
  ⟨286, 286, 1, 1, false, false, (-71), 0, 0, 0, 0, 0, (.oneTau (-264)), .plain, 671, 900, 10, true, true, true⟩,
  ⟨287, 287, 1, 1, false, false, (-71), 0, 0, 0, 0, 0, (.oneTau (-264)), .plain, 671, 900, 11, true, true, true⟩,
  ⟨288, 288, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .none, 600, 900, 7, true, true, true⟩,
  ⟨289, 289, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .none, 600, 900, 10, true, true, true⟩,
  ⟨290, 290, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .none, 600, 900, 11, true, true, true⟩,
  ⟨291, 291, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .none, 600, 900, 12, true, true, true⟩,
  ⟨292, 292, 1, 1, false, false, (-71), 0, 0, 0, 0, 0, .plain, .none, 671, 900, 9, true, true, true⟩,
  ⟨293, 293, 1, 1, false, false, (-71), 0, 0, 0, 0, 0, .plain, .none, 671, 900, 10, true, true, true⟩,
  ⟨294, 294, 1, 1, false, false, (-71), 0, 0, 0, 0, 0, .plain, .none, 671, 900, 11, true, true, true⟩,
  ⟨295, 295, 1, 1, false, false, (-71), 0, 0, 0, 0, 0, .plain, .none, 671, 900, 19, true, true, true⟩,
  ⟨296, 296, 1, 1, false, false, (-71), 0, 0, 0, 0, 0, .plain, (.oneTau (-264)), 671, 900, 10, true, true, true⟩,
  ⟨297, 297, 1, 1, false, false, (-71), 0, 0, 0, 0, 0, .plain, (.oneTau (-264)), 671, 900, 11, true, true, true⟩,
  ⟨298, 298, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .none, 600, 900, 7, true, true, true⟩,
  ⟨299, 299, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .none, 600, 900, 9, true, true, true⟩,
  ⟨300, 300, 1, 1, false, false, (-71), 0, 0, 0, 0, 0, .none, .none, 671, 900, 7, true, true, true⟩,
  ⟨301, 301, 1, 1, false, false, (-71), 0, 0, 0, 0, 0, .none, .none, 671, 900, 8, true, true, true⟩,
  ⟨302, 302, 1, 1, false, false, (-71), 0, 0, 0, 0, 0, .none, .none, 671, 900, 9, true, true, true⟩,
  ⟨303, 303, 1, 1, false, false, (-71), 0, 0, 0, 0, 0, .none, (.oneTau (-264)), 671, 900, 8, true, true, true⟩,
  ⟨304, 304, 1, 1, false, false, (-71), 0, 0, 0, 0, 0, .none, (.oneTau (-264)), 671, 900, 9, true, true, true⟩,
  ⟨305, 305, 1, 1, false, false, (-71), 0, 0, 0, 0, 0, (.oneTau (-264)), .none, 671, 900, 8, true, true, true⟩,
  ⟨306, 306, 1, 1, false, false, (-71), 0, 0, 0, 0, 0, (.oneTau (-264)), .none, 671, 900, 9, true, true, true⟩,
  ⟨307, 307, 1, 1, false, false, (-71), 0, 0, 0, 0, 0, (.oneTau (-264)), (.oneTau (-264)), 671, 720, 9, true, true, true⟩,
  ⟨308, 307, 1, 1, false, false, (-71), 49, 0, 49, 49, 49, (.oneTau (-264)), (.oneTau (-264)), 720, 900, 9, true, true, true⟩,
  ⟨309, 309, 1, 1, false, false, (-71), 0, 0, 0, 0, 0, (.oneTau (-264)), (.oneTau (-264)), 671, 720, 15, true, true, true⟩,
  ⟨310, 309, 1, 1, false, false, (-71), 49, 0, 49, 49, 49, (.oneTau (-264)), (.oneTau (-264)), 720, 900, 15, true, true, true⟩,
  ⟨311, 311, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .plain, 600, 900, 6, true, true, true⟩,
  ⟨312, 312, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .plain, 600, 900, 9, true, true, true⟩,
  ⟨313, 313, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .none, 600, 900, 6, true, true, true⟩,
  ⟨314, 314, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .none, 600, 900, 9, true, true, true⟩,
  ⟨315, 315, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 750, 8, true, true, true⟩,
  ⟨316, 316, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 900, 14, true, true, true⟩,
  ⟨317, 317, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 900, 11, true, true, true⟩,
  ⟨318, 318, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 900, 11, true, true, true⟩,
  ⟨319, 319, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 900, 24, true, true, true⟩,
  ⟨320, 320, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 750, 6, true, true, true⟩,
  ⟨321, 321, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 900, 4, true, true, true⟩,
  ⟨322, 322, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 900, 5, true, true, true⟩,
  ⟨323, 323, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 900, 5, true, true, true⟩,
  ⟨324, 324, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 900, 17, true, true, true⟩,
  ⟨325, 325, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 750, 7, true, true, true⟩,
  ⟨326, 326, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 900, 10, true, true, true⟩,
  ⟨327, 327, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 900, 10, true, true, true⟩,
  ⟨328, 328, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .plain, 600, 900, 7, true, true, true⟩,
  ⟨329, 329, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .none, .plain, 600, 900, 8, true, true, true⟩,
  ⟨330, 330, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .none, 600, 900, 7, true, true, true⟩,
  ⟨331, 331, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .none, 600, 900, 8, true, true, true⟩,
  ⟨332, 332, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 750, 15, true, true, true⟩,
  ⟨333, 333, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 900, 14, true, true, true⟩,
  ⟨334, 334, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 900, 14, true, true, true⟩,
  ⟨335, 335, 1, 1, false, false, 0, 0, 0, 0, 0, 0, .plain, .plain, 600, 900, 16, true, true, true⟩,
  ⟨336, 336, 1, 1, false, false, (-259), 0, 0, 0, 0, 0, .none, .none, 859, 900, 3, true, true, true⟩,
  ⟨337, 337, 1, 1, false, false, (-259), 0, 0, 0, 0, 0, .none, .plain, 859, 900, 7, true, true, true⟩,
  ⟨338, 338, 1, 1, false, false, (-259), 0, 0, 0, 0, 0, .none, .plain, 859, 900, 9, true, true, true⟩,
  ⟨339, 339, 1, 1, false, false, (-259), 0, 0, 0, 0, 0, .none, .plain, 859, 900, 8, true, true, true⟩,
  ⟨340, 340, 1, 1, false, false, (-259), 0, 0, 0, 0, 0, .none, .plain, 859, 900, 11, true, true, true⟩,
  ⟨341, 341, 1, 1, false, false, (-259), 0, 0, 0, 0, 0, .none, .plain, 859, 900, 10, true, true, true⟩,
  ⟨342, 342, 1, 1, false, false, (-259), 0, 0, 0, 0, 0, .plain, .none, 859, 900, 7, true, true, true⟩,
  ⟨343, 343, 1, 1, false, false, (-259), 0, 0, 0, 0, 0, .plain, .none, 859, 900, 9, true, true, true⟩,
  ⟨344, 344, 1, 1, false, false, (-259), 0, 0, 0, 0, 0, .plain, .none, 859, 900, 11, true, true, true⟩,
  ⟨345, 345, 1, 1, false, false, (-259), 0, 0, 0, 0, 0, .plain, .none, 859, 900, 8, true, true, true⟩,
  ⟨346, 346, 1, 1, false, false, (-259), 0, 0, 0, 0, 0, .plain, .none, 859, 900, 10, true, true, true⟩,
  ⟨347, 347, 1, 1, false, false, (-259), 0, 0, 0, 0, 0, .plain, .plain, 859, 900, 7, true, true, true⟩,
  ⟨348, 348, 1, 1, false, false, (-259), 0, 0, 0, 0, 0, .plain, .plain, 859, 900, 14, true, true, true⟩,
  ⟨349, 349, 1, 1, false, false, (-259), 0, 0, 0, 0, 0, .plain, .plain, 859, 900, 10, true, true, true⟩,
  ⟨350, 350, 1, 1, false, false, (-259), 0, 0, 0, 0, 0, .plain, .plain, 859, 900, 10, true, true, true⟩,
  ⟨351, 351, 1, 1, false, false, (-259), 0, 0, 0, 0, 0, .plain, .plain, 859, 900, 19, true, true, true⟩,
  ⟨352, 352, 1, 1, false, false, (-300), 0, 0, 0, 0, 0, .none, .none, 900, 1200, 3, true, true, true⟩,
  ⟨353, 353, 1, 1, false, false, (-300), 0, 0, 0, 0, 0, (.oneTau (-265)), .none, 900, 1200, 3, true, true, true⟩,
  ⟨354, 354, 1, 1, false, false, (-300), 0, 0, 0, 0, 0, .none, (.oneTau (-265)), 900, 1200, 3, true, true, true⟩,
  ⟨355, 355, 1, 1, false, false, (-300), 0, 0, 0, 0, 0, (.oneTau (-265)), (.oneTau (-265)), 900, 1200, 3, true, true, true⟩,
  ⟨356, 352, 1, 1, false, true, (-600), 0, 0, 0, 0, 0, .none, .none, 1200, 1500, 3, true, true, true⟩,
  ⟨357, 357, 1, 1, false, false, (-300), 0, 0, 0, 0, 0, .none, .plain, 900, 1200, 3, true, true, true⟩,
  ⟨358, 357, 1, 1, false, true, (-600), 0, 0, 0, 0, 0, .none, .none, 1200, 1500, 3, true, true, true⟩,
  ⟨359, 359, 1, 1, false, false, (-300), 0, 0, 0, 0, 0, .plain, .none, 900, 1200, 3, true, true, true⟩,
  ⟨360, 359, 1, 1, false, true, (-600), 0, 0, 0, 0, 0, .none, .none, 1200, 1500, 3, true, true, true⟩,
  ⟨361, 361, 1, 1, false, false, (-300), 0, 0, 0, 0, 0, .plain, .plain, 900, 1200, 3, true, true, true⟩,
  ⟨362, 361, 1, 1, false, true, (-600), 0, 0, 0, 0, 0, .none, .none, 1200, 1500, 3, true, true, true⟩,
  ⟨363, 363, 0, 0, false, true, (-900), 0, 0, 0, 0, 0, .none, .none, 1500, 3600, 1, false, false, true⟩,
  ⟨364, 264, 1, 1, false, false, 0, 150, 0, 150, 150, 150, .plain, .plain, 750, 900, 7, true, true, true⟩,
  ⟨365, 272, 1, 1, false, false, 0, 150, 0, 150, 150, 150, .plain, .plain, 750, 900, 8, true, true, true⟩,
  ⟨366, 315, 1, 1, false, false, 0, 150, 0, 150, 150, 150, .plain, .plain, 750, 900, 8, true, true, true⟩,
  ⟨367, 320, 1, 1, false, false, 0, 150, 0, 150, 150, 150, .plain, .plain, 750, 900, 6, true, true, true⟩,
  ⟨368, 325, 1, 1, false, false, 0, 150, 0, 150, 150, 150, .plain, .plain, 750, 900, 7, true, true, true⟩,
  ⟨369, 332, 1, 1, false, false, 0, 150, 0, 150, 150, 150, .plain, .plain, 750, 900, 15, true, true, true⟩,
  ⟨370, 0, 1, 1, false, false, 600, 900, 0, 900, 900, 900, .none, .none, 900, 1200, 1, true, true, false⟩,
  ⟨371, 3, 1, 1, false, false, 600, 900, 0, 900, 900, 900, .plain, .plain, 900, 1200, 7, true, true, true⟩,
  ⟨372, 6, 1, 1, false, false, 600, 900, 0, 900, 900, 900, .plain, .plain, 900, 1200, 8, true, true, true⟩,
  ⟨373, 9, 1, 1, false, false, 600, 900, 0, 900, 900, 900, .plain, .plain, 900, 1200, 9, true, true, true⟩,
  ⟨374, 12, 1, 1, false, false, 600, 900, 0, 900, 900, 900, .plain, .plain, 900, 1200, 15, true, true, true⟩,
  ⟨375, 15, 1, 1, false, false, 300, 600, 0, 600, 600, 600, .none, .none, 900, 1200, 7, true, true, true⟩,
  ⟨376, 17, 1, 1, false, false, 265, 565, 0, 565, 565, 565, .none, .plain, 900, 1200, 7, true, true, true⟩,
  ⟨377, 19, 1, 1, false, false, 300, 600, 0, 600, 600, 600, .none, .plain, 900, 1200, 7, true, true, true⟩,
  ⟨378, 21, 1, 1, false, false, 265, 565, 0, 565, 565, 565, (.oneTau (-265)), .plain, 900, 1200, 7, true, true, true⟩,
  ⟨379, 24, 1, 1, false, false, 265, 565, 0, 565, 565, 565, .plain, .none, 900, 1200, 7, true, true, true⟩,
  ⟨380, 26, 1, 1, false, false, 300, 600, 0, 600, 600, 600, .plain, .none, 900, 1200, 7, true, true, true⟩,
  ⟨381, 28, 1, 1, false, false, 265, 565, 0, 565, 565, 565, .plain, (.oneTau (-265)), 900, 1200, 7, true, true, true⟩,
  ⟨382, 31, 1, 1, false, false, 300, 600, 0, 600, 600, 600, .none, .none, 900, 1200, 8, true, true, true⟩,
  ⟨383, 33, 1, 1, false, false, 265, 565, 0, 565, 565, 565, .plain, .plain, 900, 1200, 8, true, true, true⟩,
  ⟨384, 35, 1, 1, false, false, 265, 565, 0, 565, 565, 565, .none, .plain, 900, 1200, 8, true, true, true⟩,
  ⟨385, 37, 1, 1, false, false, 300, 600, 0, 600, 600, 600, .none, .plain, 900, 1200, 8, true, true, true⟩,
  ⟨386, 39, 1, 1, false, false, 265, 565, 0, 565, 565, 565, (.oneTau (-265)), .plain, 900, 1200, 8, true, true, true⟩,
  ⟨387, 41, 1, 1, false, false, 265, 565, 0, 565, 565, 565, .plain, .none, 900, 1200, 8, true, true, true⟩,
  ⟨388, 43, 1, 1, false, false, 300, 600, 0, 600, 600, 600, .plain, .none, 900, 1200, 8, true, true, true⟩,
  ⟨389, 45, 1, 1, false, false, 265, 565, 0, 565, 565, 565, .plain, (.oneTau (-265)), 900, 1200, 8, true, true, true⟩,
  ⟨390, 47, 1, 1, false, false, 300, 600, 0, 600, 600, 600, .none, .none, 900, 1200, 9, true, true, true⟩,
  ⟨391, 49, 1, 1, false, false, 265, 565, 0, 565, 565, 565, .plain, .plain, 900, 1200, 9, true, true, true⟩,
  ⟨392, 51, 1, 1, false, false, 265, 565, 0, 565, 565, 565, .none, .plain, 900, 1200, 9, true, true, true⟩,
  ⟨393, 53, 1, 1, false, false, 300, 600, 0, 600, 600, 600, .none, .plain, 900, 1200, 9, true, true, true⟩,
  ⟨394, 55, 1, 1, false, false, 265, 565, 0, 565, 565, 565, (.oneTau (-265)), .plain, 900, 1200, 9, true, true, true⟩,
  ⟨395, 58, 1, 1, false, false, 265, 565, 0, 565, 565, 565, .plain, .none, 900, 1200, 9, true, true, true⟩,
  ⟨396, 60, 1, 1, false, false, 300, 600, 0, 600, 600, 600, .plain, .none, 900, 1200, 9, true, true, true⟩,
  ⟨397, 62, 1, 1, false, false, 265, 565, 0, 565, 565, 565, .plain, (.oneTau (-265)), 900, 1200, 9, true, true, true⟩,
  ⟨398, 65, 1, 1, false, false, 265, 565, 0, 565, 565, 565, .plain, .plain, 900, 1200, 10, true, true, true⟩,
  ⟨399, 67, 1, 1, false, false, 265, 565, 0, 565, 565, 565, .plain, .plain, 900, 1200, 13, true, true, true⟩,
  ⟨400, 69, 1, 1, false, false, 300, 600, 0, 600, 600, 600, .none, .none, 900, 1200, 15, true, true, true⟩,
  ⟨401, 71, 1, 1, false, false, 265, 565, 0, 565, 565, 565, .plain, .plain, 900, 1200, 15, true, true, true⟩,
  ⟨402, 73, 1, 1, false, false, 300, 600, 0, 600, 600, 600, .plain, .plain, 900, 1200, 15, true, true, true⟩,
  ⟨403, 75, 1, 1, false, false, 265, 565, 0, 565, 565, 565, .none, .plain, 900, 1200, 15, true, true, true⟩,
  ⟨404, 77, 1, 1, false, false, 300, 600, 0, 600, 600, 600, .none, .plain, 900, 1200, 15, true, true, true⟩,
  ⟨405, 79, 1, 1, false, false, 265, 565, 0, 565, 565, 565, (.oneTau (-265)), .plain, 900, 1200, 15, true, true, true⟩,
  ⟨406, 81, 1, 1, false, false, 265, 565, 0, 565, 565, 565, .plain, .none, 900, 1200, 15, true, true, true⟩,
  ⟨407, 83, 1, 1, false, false, 300, 600, 0, 600, 600, 600, .plain, .none, 900, 1200, 15, true, true, true⟩,
  ⟨408, 85, 1, 1, false, false, 265, 565, 0, 565, 565, 565, .plain, (.oneTau (-265)), 900, 1200, 15, true, true, true⟩,
  ⟨409, 87, 1, 1, false, false, 265, 565, 0, 565, 565, 565, .plain, .plain, 900, 1200, 16, true, true, true⟩,
  ⟨410, 89, 1, 1, false, false, 300, 600, 0, 600, 600, 600, .plain, .plain, 900, 1200, 16, true, true, true⟩,
  ⟨411, 91, 1, 1, false, false, 265, 565, 0, 565, 565, 565, .plain, .plain, 900, 1200, 11, true, true, true⟩,
  ⟨412, 93, 1, 1, false, false, 300, 600, 0, 600, 600, 600, .plain, .plain, 900, 1200, 17, true, true, true⟩,
  ⟨413, 254, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .none, 900, 1200, 7, true, true, true⟩,
  ⟨414, 255, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .none, 900, 1200, 3, true, true, true⟩,
  ⟨415, 256, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .plain, 900, 1200, 7, true, true, true⟩,
  ⟨416, 257, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .plain, 900, 1200, 9, true, true, true⟩,
  ⟨417, 258, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .plain, 900, 1200, 8, true, true, true⟩,
  ⟨418, 259, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .plain, 900, 1200, 10, true, true, true⟩,
  ⟨419, 260, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .none, 900, 1200, 7, true, true, true⟩,
  ⟨420, 261, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .none, 900, 1200, 9, true, true, true⟩,
  ⟨421, 262, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .none, 900, 1200, 8, true, true, true⟩,
  ⟨422, 263, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .none, 900, 1200, 10, true, true, true⟩,
  ⟨423, 265, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .plain, 900, 1200, 11, true, true, true⟩,
  ⟨424, 266, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .plain, 900, 1200, 10, true, true, true⟩,
  ⟨425, 267, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .plain, 900, 1200, 10, true, true, true⟩,
  ⟨426, 268, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .plain, 900, 1200, 17, true, true, true⟩,
  ⟨427, 269, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .none, 900, 1200, 7, true, true, true⟩,
  ⟨428, 270, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .none, 900, 1200, 9, true, true, true⟩,
  ⟨429, 271, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .none, 900, 1200, 11, true, true, true⟩,
  ⟨430, 273, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .plain, 900, 1200, 11, true, true, true⟩,
  ⟨431, 274, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .plain, 900, 1200, 20, true, true, true⟩,
  ⟨432, 275, 1, 1, false, false, (-71), 229, 0, 229, 229, 229, .plain, .plain, 900, 1200, 11, true, true, true⟩,
  ⟨433, 276, 1, 1, false, false, (-71), 229, 0, 229, 229, 229, .plain, .plain, 900, 1200, 19, true, true, true⟩,
  ⟨434, 277, 1, 1, false, false, (-71), 229, 0, 229, 229, 229, .plain, .plain, 900, 1200, 28, true, true, true⟩,
  ⟨435, 278, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .plain, 900, 1200, 7, true, true, true⟩,
  ⟨436, 279, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .plain, 900, 1200, 10, true, true, true⟩,
  ⟨437, 280, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .plain, 900, 1200, 11, true, true, true⟩,
  ⟨438, 281, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .plain, 900, 1200, 12, true, true, true⟩,
  ⟨439, 282, 1, 1, false, false, (-71), 229, 0, 229, 229, 229, .none, .plain, 900, 1200, 9, true, true, true⟩,
  ⟨440, 283, 1, 1, false, false, (-71), 229, 0, 229, 229, 229, .none, .plain, 900, 1200, 10, true, true, true⟩,
  ⟨441, 284, 1, 1, false, false, (-71), 229, 0, 229, 229, 229, .none, .plain, 900, 1200, 11, true, true, true⟩,
  ⟨442, 285, 1, 1, false, false, (-71), 229, 0, 229, 229, 229, .none, .plain, 900, 1200, 19, true, true, true⟩,
  ⟨443, 286, 1, 1, false, false, (-71), 229, 0, 229, 229, 229, (.oneTau (-264)), .plain, 900, 1200, 10, true, true, true⟩,
  ⟨444, 287, 1, 1, false, false, (-71), 229, 0, 229, 229, 229, (.oneTau (-264)), .plain, 900, 1200, 11, true, true, true⟩,
  ⟨445, 288, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .none, 900, 1200, 7, true, true, true⟩,
  ⟨446, 289, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .none, 900, 1200, 10, true, true, true⟩,
  ⟨447, 290, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .none, 900, 1200, 11, true, true, true⟩,
  ⟨448, 291, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .none, 900, 1200, 12, true, true, true⟩,
  ⟨449, 292, 1, 1, false, false, (-71), 229, 0, 229, 229, 229, .plain, .none, 900, 1200, 9, true, true, true⟩,
  ⟨450, 293, 1, 1, false, false, (-71), 229, 0, 229, 229, 229, .plain, .none, 900, 1200, 10, true, true, true⟩,
  ⟨451, 294, 1, 1, false, false, (-71), 229, 0, 229, 229, 229, .plain, .none, 900, 1200, 11, true, true, true⟩,
  ⟨452, 295, 1, 1, false, false, (-71), 229, 0, 229, 229, 229, .plain, .none, 900, 1200, 19, true, true, true⟩,
  ⟨453, 296, 1, 1, false, false, (-71), 229, 0, 229, 229, 229, .plain, (.oneTau (-264)), 900, 1200, 10, true, true, true⟩,
  ⟨454, 297, 1, 1, false, false, (-71), 229, 0, 229, 229, 229, .plain, (.oneTau (-264)), 900, 1200, 11, true, true, true⟩,
  ⟨455, 298, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .none, 900, 1200, 7, true, true, true⟩,
  ⟨456, 299, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .none, 900, 1200, 9, true, true, true⟩,
  ⟨457, 300, 1, 1, false, false, (-71), 229, 0, 229, 229, 229, .none, .none, 900, 1200, 7, true, true, true⟩,
  ⟨458, 301, 1, 1, false, false, (-71), 229, 0, 229, 229, 229, .none, .none, 900, 1200, 8, true, true, true⟩,
  ⟨459, 302, 1, 1, false, false, (-71), 229, 0, 229, 229, 229, .none, .none, 900, 1200, 9, true, true, true⟩,
  ⟨460, 303, 1, 1, false, false, (-71), 229, 0, 229, 229, 229, .none, (.oneTau (-264)), 900, 1200, 8, true, true, true⟩,
  ⟨461, 304, 1, 1, false, false, (-71), 229, 0, 229, 229, 229, .none, (.oneTau (-264)), 900, 1200, 9, true, true, true⟩,
  ⟨462, 305, 1, 1, false, false, (-71), 229, 0, 229, 229, 229, (.oneTau (-264)), .none, 900, 1200, 8, true, true, true⟩,
  ⟨463, 306, 1, 1, false, false, (-71), 229, 0, 229, 229, 229, (.oneTau (-264)), .none, 900, 1200, 9, true, true, true⟩,
  ⟨464, 307, 1, 1, false, false, (-71), 229, 0, 229, 229, 229, (.oneTau (-264)), (.oneTau (-264)), 900, 1200, 9, true, true, true⟩,
  ⟨465, 309, 1, 1, false, false, (-71), 229, 0, 229, 229, 229, (.oneTau (-264)), (.oneTau (-264)), 900, 1200, 15, true, true, true⟩,
  ⟨466, 311, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .plain, 900, 1200, 6, true, true, true⟩,
  ⟨467, 312, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .plain, 900, 1200, 9, true, true, true⟩,
  ⟨468, 313, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .none, 900, 1200, 6, true, true, true⟩,
  ⟨469, 314, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .none, 900, 1200, 9, true, true, true⟩,
  ⟨470, 316, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .plain, 900, 1200, 14, true, true, true⟩,
  ⟨471, 317, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .plain, 900, 1200, 11, true, true, true⟩,
  ⟨472, 318, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .plain, 900, 1200, 11, true, true, true⟩,
  ⟨473, 319, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .plain, 900, 1200, 24, true, true, true⟩,
  ⟨474, 321, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .plain, 900, 1200, 4, true, true, true⟩,
  ⟨475, 322, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .plain, 900, 1200, 5, true, true, true⟩,
  ⟨476, 323, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .plain, 900, 1200, 5, true, true, true⟩,
  ⟨477, 324, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .plain, 900, 1200, 17, true, true, true⟩,
  ⟨478, 326, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .plain, 900, 1200, 10, true, true, true⟩,
  ⟨479, 327, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .plain, 900, 1200, 10, true, true, true⟩,
  ⟨480, 328, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .plain, 900, 1200, 7, true, true, true⟩,
  ⟨481, 329, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .none, .plain, 900, 1200, 8, true, true, true⟩,
  ⟨482, 330, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .none, 900, 1200, 7, true, true, true⟩,
  ⟨483, 331, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .none, 900, 1200, 8, true, true, true⟩,
  ⟨484, 333, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .plain, 900, 1200, 14, true, true, true⟩,
  ⟨485, 334, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .plain, 900, 1200, 14, true, true, true⟩,
  ⟨486, 335, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .plain, 900, 1200, 16, true, true, true⟩,
  ⟨487, 336, 1, 1, false, false, (-259), 41, 0, 41, 41, 41, .none, .none, 900, 1200, 3, true, true, true⟩,
  ⟨488, 337, 1, 1, false, false, (-259), 41, 0, 41, 41, 41, .none, .plain, 900, 1200, 7, true, true, true⟩,
  ⟨489, 338, 1, 1, false, false, (-259), 41, 0, 41, 41, 41, .none, .plain, 900, 1200, 9, true, true, true⟩,
  ⟨490, 339, 1, 1, false, false, (-259), 41, 0, 41, 41, 41, .none, .plain, 900, 1200, 8, true, true, true⟩,
  ⟨491, 340, 1, 1, false, false, (-259), 41, 0, 41, 41, 41, .none, .plain, 900, 1200, 11, true, true, true⟩,
  ⟨492, 341, 1, 1, false, false, (-259), 41, 0, 41, 41, 41, .none, .plain, 900, 1200, 10, true, true, true⟩,
  ⟨493, 342, 1, 1, false, false, (-259), 41, 0, 41, 41, 41, .plain, .none, 900, 1200, 7, true, true, true⟩,
  ⟨494, 343, 1, 1, false, false, (-259), 41, 0, 41, 41, 41, .plain, .none, 900, 1200, 9, true, true, true⟩,
  ⟨495, 344, 1, 1, false, false, (-259), 41, 0, 41, 41, 41, .plain, .none, 900, 1200, 11, true, true, true⟩,
  ⟨496, 345, 1, 1, false, false, (-259), 41, 0, 41, 41, 41, .plain, .none, 900, 1200, 8, true, true, true⟩,
  ⟨497, 346, 1, 1, false, false, (-259), 41, 0, 41, 41, 41, .plain, .none, 900, 1200, 10, true, true, true⟩,
  ⟨498, 347, 1, 1, false, false, (-259), 41, 0, 41, 41, 41, .plain, .plain, 900, 1200, 7, true, true, true⟩,
  ⟨499, 348, 1, 1, false, false, (-259), 41, 0, 41, 41, 41, .plain, .plain, 900, 1200, 14, true, true, true⟩,
  ⟨500, 349, 1, 1, false, false, (-259), 41, 0, 41, 41, 41, .plain, .plain, 900, 1200, 10, true, true, true⟩,
  ⟨501, 350, 1, 1, false, false, (-259), 41, 0, 41, 41, 41, .plain, .plain, 900, 1200, 10, true, true, true⟩,
  ⟨502, 351, 1, 1, false, false, (-259), 41, 0, 41, 41, 41, .plain, .plain, 900, 1200, 19, true, true, true⟩,
  ⟨503, 264, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .plain, 900, 1200, 7, true, true, true⟩,
  ⟨504, 272, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .plain, 900, 1200, 8, true, true, true⟩,
  ⟨505, 315, 1, 1, false, false, 0, 300, 0, 150, 150, 300, .plain, .plain, 900, 1200, 8, true, true, true⟩,
  ⟨506, 320, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .plain, 900, 1200, 6, true, true, true⟩,
  ⟨507, 325, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .plain, 900, 1200, 7, true, true, true⟩,
  ⟨508, 332, 1, 1, false, false, 0, 300, 0, 300, 300, 300, .plain, .plain, 900, 1200, 15, true, true, true⟩,
  ⟨505, 315, 1, 1, false, false, 0, 300, 150, 300, 300, 150, .plain, .plain, 900, 1200, 8, true, true, true⟩
]

/-- Total lookup with an inert out-of-range value; classifications use identifiers below 510. -/
def V10ExpectedMeta (i : ℕ) : V10NodeMeta :=
  v10ExpectedRows.getD i
    ⟨0, 0, 0, 0, false, true, -900, 0, 0, 0, 0, 0, .none, .none,
      0, 0, 1, false, false, false⟩

def v10DPCanon (i : ℕ) : ℕ := (V10ExpectedMeta i).canonId

set_option maxRecDepth 4000 in
theorem v10ExpectedRows_length : v10ExpectedRows.length = 510 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem v10ExpectedMeta_bounds (i : Fin 510) :
    (V10ExpectedMeta i).canonId < 510 ∧
    (V10ExpectedMeta i).leftAnc < 4 ∧ (V10ExpectedMeta i).rightAnc < 4 ∧
    0 ≤ (V10ExpectedMeta i).hiT_delta ∧
    0 ≤ (V10ExpectedMeta i).bLo ∧
    (V10ExpectedMeta i).bLo ≤ (V10ExpectedMeta i).bHi ∧
    (V10ExpectedMeta i).bHi ≤ (V10ExpectedMeta i).hiT_delta ∧
    -900 ≤ (V10ExpectedMeta i).W_lo - (V10ExpectedMeta i).hiT_delta ∧
    (V10ExpectedMeta i).W_lo - (V10ExpectedMeta i).hiT_delta ≤ 600 := by
  revert i
  decide

set_option maxRecDepth 4000 in
/-- Documents both sound `dMin` corrections against the initial catalog dump:
`ch2A_mid_ov1x_0_h2*` (`272, 365, 504 -> 8`) and all 38 lifted `m5i_v10` rows
(`min(L4 + R4) + 2` instead of `+ 4`, matching true `intLen = L4 + R4 + 2`). -/
theorem v10ExpectedMeta_dMin_corrections :
    (V10ExpectedMeta 272).dMin = 8 ∧ (V10ExpectedMeta 365).dMin = 8 ∧
      (V10ExpectedMeta 504).dMin = 8 ∧
    (V10ExpectedMeta 311).dMin = 6 ∧ (V10ExpectedMeta 315).dMin = 8 ∧
      (V10ExpectedMeta 321).dMin = 4 ∧ (V10ExpectedMeta 366).dMin = 8 ∧
      (V10ExpectedMeta 474).dMin = 4 ∧ (V10ExpectedMeta 505).dMin = 8 ∧
      (V10ExpectedMeta 509).dMin = 8 := by decide

set_option maxRecDepth 4000 in
theorem v10ExpectedMeta_c7_canon :
    v10DPCanon 15 = 15 ∧ v10DPCanon 16 = 15 ∧ v10DPCanon 375 = 15 := by decide

set_option maxRecDepth 4000 in
theorem v10ExpectedMeta_flank_split :
    (V10ExpectedMeta 505).canonId = (V10ExpectedMeta 509).canonId ∧
    (V10ExpectedMeta 505).bLo = 0 ∧ (V10ExpectedMeta 505).bHi = 150 ∧
    (V10ExpectedMeta 509).bLo = 150 ∧ (V10ExpectedMeta 509).bHi = 300 ∧
    (V10ExpectedMeta 505).hiT_delta = 300 ∧
    (V10ExpectedMeta 509).hiT_delta = 300 := by decide

/-- A geometric class together with its chosen, rather than existential, allocation bin. -/
structure V10ClassRecord where
  cls : ClassV9
  bLo : ℤ
  bHi : ℤ

/-- The low half of the allocation split. -/
theorem flankBinOK_505 {sl : ℝ} (h0 : 0 ≤ sl) (h150 : sl ≤ 150 * ddeg) :
    FlankBinOK 300 0 150 sl := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · simpa only [Int.cast_zero, zero_mul, Int.cast_ofNat] using
      (le_min (show (0 : ℝ) ≤ 300 * ddeg by have := ddeg_pos; positivity) h0)
  · change min (300 * ddeg) sl ≤ 150 * ddeg
    exact (min_le_right _ _).trans h150

/-- The high half also covers slack above the total allocation of 300. -/
theorem flankBinOK_509 {sl : ℝ} (h150 : 150 * ddeg ≤ sl) :
    FlankBinOK 300 150 300 sl := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · change 150 * ddeg ≤ min (300 * ddeg) sl
    exact le_min (by have := ddeg_pos; linarith) h150
  · exact min_le_left _ _

/-- Equality at 150 is assigned to node 505. -/
noncomputable def flankSplitRecord (cls : ClassV9) : V10ClassRecord :=
  if cls.slL ≤ 150 * ddeg then
    ⟨{ cls with nodeId := 505 }, 0, 150⟩
  else
    ⟨{ cls with nodeId := 509 }, 150, 300⟩

theorem flankSplitRecord_low {cls : ClassV9} (h : cls.slL ≤ 150 * ddeg) :
    (flankSplitRecord cls).cls.nodeId = 505 ∧
      (flankSplitRecord cls).bLo = 0 ∧ (flankSplitRecord cls).bHi = 150 := by
  simp [flankSplitRecord, h]

theorem flankSplitRecord_high {cls : ClassV9} (h : 150 * ddeg < cls.slL) :
    (flankSplitRecord cls).cls.nodeId = 509 ∧
      (flankSplitRecord cls).bLo = 150 ∧ (flankSplitRecord cls).bHi = 300 := by
  simp [flankSplitRecord, not_le.mpr h]

theorem flankSplitRecord_bin {cls : ClassV9} (hΔ : cls.Δ = 300) (h0 : 0 ≤ cls.slL) :
    FlankBinOK (flankSplitRecord cls).cls.Δ (flankSplitRecord cls).bLo
      (flankSplitRecord cls).bHi (flankSplitRecord cls).cls.slL := by
  unfold flankSplitRecord
  split_ifs with h
  · exact hΔ ▸ flankBinOK_505 h0 h
  · exact hΔ ▸ flankBinOK_509 (le_of_lt (not_le.mp h))

theorem flankSplitRecord_node_lt (cls : ClassV9) :
    (flankSplitRecord cls).cls.nodeId < 510 := by
  unfold flankSplitRecord
  split_ifs <;> norm_num

variable {M : MinimalCounterexample19_72} {C : OuterBoundary M.X}
  {r : Fin (numIntervals C)}

/-- A column with three upper neighbors costs at least two real defect units. -/
theorem st3_le_hReal (hS : CleanStrip C r) {j : ℕ}
    (hj : 1 ≤ j) (hend : j + 2 ≤ intLen C r)
    (hst : v10ColState C r j = .st3) : 2 ≤ hReal C r := by
  apply (le_hReal_iff 2).mpr
  have hc := concCredit_le_cleanConc (v10_col3_credit hS hj hend hst)
  norm_num
  linarith

/-- In particular no interior column is `st3` in either of the first two clean families. -/
theorem no_st3_of_hReal_le_one (hS : CleanStrip C r) (hh : hReal C r ≤ 1)
    {j : ℕ} (hj : 1 ≤ j) (hend : j + 2 ≤ intLen C r) :
    v10ColState C r j ≠ .st3 := by
  intro hs
  have := st3_le_hReal hS hj hend hs
  omega

/-- The left free flank has exactly two upper neighbors when its column is `st2`. -/
theorem left_flank_exact (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
    (hs : v10ColState C r 1 = .st2) :
    LFreeAt C r ∧ v10ColState C r 1 = .st2 ∧ (apexUpper C r 0).card = 2 := by
  refine ⟨lFreeAt_of_st2 hS hD hs, hs, ?_⟩
  exact (v10ColState_st2_iff 1).mp hs

/-- The right-hand version uses the actual final interior column. -/
theorem right_flank_exact (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
    (hs : v10ColState C r (intLen C r - 2) = .st2) :
    RFreeAt C r (intLen C r - 3) ∧
      v10ColState C r (intLen C r - 2) = .st2 ∧
      (apexUpper C r (intLen C r - 3)).card = 2 := by
  have hn : intLen C r = (intLen C r - 3) + 3 := by omega
  have hi : (intLen C r - 3) + 1 = intLen C r - 2 := by omega
  refine ⟨rFreeAt_of_st2 hS hn (by simpa only [hi] using hs), hs, ?_⟩
  have hc := (v10ColState_st2_iff (intLen C r - 2)).mp hs
  simpa only [v10Upper, Nat.sub_sub] using hc

/-- In the low-defect clean families, a multi-upper column has exactly two neighbors. -/
theorem st2_of_two_le_upper_of_hReal_le_one (hS : CleanStrip C r)
    (hh : hReal C r ≤ 1) {j : ℕ} (hj : 1 ≤ j) (hend : j + 2 ≤ intLen C r)
    (hcard : 2 ≤ (v10Upper C r j).card) : v10ColState C r j = .st2 := by
  apply (v10ColState_st2_iff j).mpr
  have hle := v10Upper_card_le_three hS hj hend
  have hne : (v10Upper C r j).card ≠ 3 := fun hc =>
    no_st3_of_hReal_le_one hS hh hj hend ((v10ColState_st3_iff hS hj hend).mpr hc)
  omega

/-- This direction needs the defect bound: the free predicate alone only gives card ≥ 2. -/
theorem left_free_st2_of_hReal_le_one (hS : CleanStrip C r)
    (hh : hReal C r ≤ 1) (hD : 3 ≤ intLen C r) (hL : LFreeAt C r) :
    v10ColState C r 1 = .st2 ∧ (apexUpper C r 0).card = 2 := by
  have hs := st2_of_two_le_upper_of_hReal_le_one hS hh (j := 1)
    (by omega) hD hL.2.2
  exact ⟨hs, (v10ColState_st2_iff 1).mp hs⟩

theorem right_free_st2_of_hReal_le_one (hS : CleanStrip C r)
    (hh : hReal C r ≤ 1) {n : ℕ} (hR : RFreeAt C r n) :
    v10ColState C r (n + 1) = .st2 ∧ (apexUpper C r n).card = 2 := by
  have hs := st2_of_two_le_upper_of_hReal_le_one hS hh (j := n + 1)
    (by omega) (by have := hR.1; omega)
    (by simpa only [v10Upper_succ] using hR.2.2.2)
  exact ⟨hs, by simpa only [v10Upper_succ] using (v10ColState_st2_iff (n + 1)).mp hs⟩

/-- Changing an identifier preserves geometric soundness, but says nothing about metadata. -/
theorem classV9OK_relabel {cls : ClassV9} (h : ClassV9OK C r cls) (sid : ℕ) :
    ClassV9OK C r { cls with nodeId := sid } :=
  ⟨h.hzone, h.hΔ, h.hcov, h.hhiT, h.hW_lo, h.hW_hi, h.hflL, h.hflR,
    h.hgeom, h.hLA, h.hRA⟩

/-- The split preserves the input's geometric certificate. Exact node metadata is separate. -/
theorem flankSplitRecord_classOK {cls : ClassV9} (h : ClassV9OK C r cls) :
    ClassV9OK C r (flankSplitRecord cls).cls := by
  unfold flankSplitRecord
  split_ifs <;> exact classV9OK_relabel h _

/-- Mode 1 cannot be produced by either of the M1 branches. -/
theorem emV9_one_overlap {a b : ClassV9} (he : emV9 a b = 1) :
    a.flR.isM1 = false ∧ b.flL.isM1 = false ∧
      FlankTagV9.mergeable a.flR b.flL = true ∧ ¬ Disjoint a.UR b.UL := by
  classical
  unfold emV9 at he
  split_ifs at he with hb hbc ha hac hm <;> simp_all

theorem emSeqV9_one_overlap (recOf : Fin (numIntervals C) → V10ClassRecord)
    (he : emSeqV9 C (fun i => (recOf i).cls) r = 1) :
    ¬ Disjoint (recOf r).cls.UR
      (recOf (cycNext (numIntervals_pos C) r)).cls.UL :=
  (emV9_one_overlap he).2.2.2

/-! ## Actual third neighbors at arbitrary M1 edges -/

noncomputable def m1ActualA (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Plane :=
  bdFirstOutNb M.X C (deg3Idx C r)

noncomputable def m1ActualB (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Plane :=
  bdFirstInNb M.X C (deg3Idx C (cycNext (numIntervals_pos C) r))

/-- The index identity needs only the one-edge interval length. -/
theorem m1_next_index (h : IsM1Edge C r) :
    C.poly.next (deg3Idx C r) = deg3Idx C (cycNext (numIntervals_pos C) r) := by
  have h1 := intVert_next C r 0
  rw [intVert_zero, show (0 : ℕ) + 1 = intLen C r from h.1.symm, intVert_last] at h1
  exact h1

theorem m1_actual_neighbors :
    m1ActualA C r ∈ unitNbs M.X (C.poly.v (deg3Idx C r)) ∧
    m1ActualB C r ∈ unitNbs M.X (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) := by
  exact ⟨bdIntNbs_subset C _ (bdFlank_spec M.hX C _ (deg3Idx_deg C r).ge).1,
    bdIntNbs_subset C _ (bdFlank_spec M.hX C _ (deg3Idx_deg C _).ge).2.2.1⟩

/-- None of these facts assumes triangular neighboring boundary edges. -/
theorem m1_actual_geometry (h : IsM1Edge C r) :
    m1ActualA C r ∈ M.X ∧ m1ActualB C r ∈ M.X ∧
    dist (C.poly.v (deg3Idx C r)) (m1ActualB C r) ≠ 1 ∧
    dist (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) (m1ActualA C r) ≠ 1 ∧
    m1ActualA C r ≠ m1ActualB C r ∧ 1 ≤ dist (m1ActualA C r) (m1ActualB C r) ∧
    Real.pi / 3 ≤ m1AlphaOut C r ∧ Real.pi / 3 ≤ m1BetaIn C r ∧
    0 ≤ m1Delta C r ∧
    m1AlphaOut C r ≤ 2 * Real.pi / 3 + m1Delta C r ∧
    m1BetaIn C r ≤ 2 * Real.pi / 3 + m1Delta C r := by
  obtain ⟨haX, haD⟩ := Finset.mem_filter.mp (m1_actual_neighbors (C := C) (r := r)).1
  obtain ⟨hbX, hbD⟩ := Finset.mem_filter.mp (m1_actual_neighbors (C := C) (r := r)).2
  have hn := m1_next_index h
  have hna : dist (C.poly.v (deg3Idx C r)) (m1ActualB C r) ≠ 1 := by
    intro hd
    exact h.2 ((isTriEdge_iff_exists_common_nb C _).mpr ⟨_, hbX, hd, by rw [hn]; exact hbD⟩)
  have hnb : dist (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) (m1ActualA C r) ≠ 1 := by
    intro hd
    exact h.2 ((isTriEdge_iff_exists_common_nb C _).mpr ⟨_, haX, haD, by rw [hn]; exact hd⟩)
  have hab : m1ActualA C r ≠ m1ActualB C r := fun he => hna (he ▸ haD)
  have hα : Real.pi / 3 ≤ m1AlphaOut C r :=
    (bdFlank_spec M.hX C _ (deg3Idx_deg C r).ge).2.2.2.2.1
  have hβ : Real.pi / 3 ≤ m1BetaIn C r :=
    (bdFlank_spec M.hX C _ (deg3Idx_deg C _).ge).2.2.2.2.2
  refine ⟨haX, hbX, hna, hnb, hab, M.hX haX hbX hab, hα, hβ, h.m1Delta_nonneg, ?_, ?_⟩
  · unfold m1Delta; linarith
  · unfold m1Delta; linarith

/-- At a degree-three vertex, any interior neighbor is the unique third neighbor. -/
theorem bdIntNb_eq_firstOut {i : Fin C.poly.verts.length}
    (hd : (unitNbs M.X (C.poly.v i)).card = 3) {u : Plane}
    (hu : u ∈ bdIntNbs M.X C i) : u = bdFirstOutNb M.X C i := by
  have hc : (bdIntNbs M.X C i).card = 1 := by rw [bdIntNbs_card, hd]
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc
  have hf := (bdFlank_spec M.hX C i hd.ge).1
  rw [hq, Finset.mem_singleton] at hu hf
  exact hu.trans hf.symm

theorem m1_actualA_eq_apex (ht : isTriEdge M.X C (C.poly.prev (deg3Idx C r))) :
    m1ActualA C r = m1ApexL C r := by
  classical
  obtain ⟨hneP, _, hneN, _, hn⟩ := deg3_unitNbs_of_tri_in C _ (deg3Idx_deg C r) ht
  have hq : m1ApexL C r ∈ unitNbs M.X (C.poly.v (deg3Idx C r)) := by
    rw [hn]; simp [m1ApexL]
  have hqi : m1ApexL C r ∈ bdIntNbs M.X C (deg3Idx C r) :=
    Finset.mem_erase.mpr ⟨hneP, Finset.mem_erase.mpr ⟨hneN, hq⟩⟩
  exact (bdIntNb_eq_firstOut (deg3Idx_deg C r) hqi).symm

theorem m1_actualB_eq_apex
    (ht : isTriEdge M.X C (deg3Idx C (cycNext (numIntervals_pos C) r))) :
    m1ActualB C r = m1ApexR C r := by
  classical
  obtain ⟨hneP, _, hneN, _, hn⟩ := deg3_unitNbs_of_tri_out C _ (deg3Idx_deg C _) ht
  have hq : m1ApexR C r ∈ unitNbs M.X (C.poly.v (deg3Idx C (cycNext (numIntervals_pos C) r))) := by
    rw [hn]; simp [m1ApexR]
  have hqi : m1ApexR C r ∈ bdIntNbs M.X C (deg3Idx C (cycNext (numIntervals_pos C) r)) :=
    Finset.mem_erase.mpr ⟨hneP, Finset.mem_erase.mpr ⟨hneN, hq⟩⟩
  have he := (bdIntNb_eq_firstOut (deg3Idx_deg C _) hqi).symm
  have hf := (bdDeg3_angle_eq M.hX C _ (deg3Idx_deg C (cycNext (numIntervals_pos C) r))).1
  exact hf.symm.trans he

/-- The actual incoming third neighbor in the previous boundary edge frame. -/
theorem bdFirstIn_prev_frame (i₀ : Fin C.poly.verts.length) (k : ℕ)
    (hd : (unitNbs M.X (C.poly.v (shiftVert C i₀ (k + 1)))).card = 3) :
    bdFirstInNb M.X C (shiftVert C i₀ (k + 1)) =
      C.poly.v (shiftVert C i₀ (k + 1)) +
        uVec (walkAngle C i₀ k + Real.pi - bdBetaIn M.X C (shiftVert C i₀ (k + 1))) := by
  have hsp := bdFlank_spec M.hX C _ hd.ge
  have hdout := (Finset.mem_filter.mp (bdIntNbs_subset C _ hsp.1)).2
  have hsplit := bdDeg3_angle_eq M.hX C _ hd
  have hrep : bdFirstOutNb M.X C (shiftVert C i₀ (k + 1)) =
      C.poly.v (shiftVert C i₀ (k + 1)) +
        uVec (walkAngle C i₀ (k + 1) + bdAlphaOut M.X C (shiftVert C i₀ (k + 1))) := by
    simpa only [bdAlphaOut, shiftVert_next] using bdNb_eq_add_uVec C i₀ (k + 1) hdout
  rw [← hsplit.1, hrep, walkAngle_succ]
  congr 2
  linarith [hsplit.2]

/-- One-sided frame: no condition on the boundary edge following the M1 edge. -/
theorem m1_left_frame_gen {rL : Fin (numIntervals C)} {n : ℕ}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : IsM1Edge C r)
    (ht : isTriEdge M.X C (C.poly.prev (deg3Idx C r)))
    (hlenL : intLen C rL = n + 3) :
    intVert C rL (n + 3) = deg3Idx C r ∧
    intVert C rL (n + 4) = deg3Idx C (cycNext (numIntervals_pos C) r) ∧
    C.poly.prev (deg3Idx C r) = intVert C rL (n + 2) ∧
    walkAngle C (deg3Idx C rL) (n + 3) =
      walkAngle C (deg3Idx C rL) (n + 2) + 2 * Real.pi / 3 - m1AlphaOut C r ∧
    m1ActualB C r = C.poly.v (intVert C rL (n + 4)) +
      uVec (walkAngle C (deg3Idx C rL) (n + 2) + 2 * Real.pi / 3 - m1Delta C r) := by
  have hn := m1_next_index h
  have e3 : intVert C rL (n + 3) = deg3Idx C r := by
    rw [← hlenL, intVert_last, hr]
  have e4 : intVert C rL (n + 4) = deg3Idx C (cycNext (numIntervals_pos C) r) := by
    rw [← intVert_next C rL (n + 3), e3, hn]
  have e2 : C.poly.prev (deg3Idx C r) = intVert C rL (n + 2) := by
    rw [← e3]; exact intVert_prev_succ C rL (n + 2)
  have hβ := bdBetaIn_eq_pi_div_three_of_isTri M.hX C _ (deg3Idx_deg C r).ge ht
  have hpa : C.poly.polyAngle (deg3Idx C r) = Real.pi / 3 + m1AlphaOut C r := by
    have := (bdDeg3_angle_eq M.hX C _ (deg3Idx_deg C r)).2
    change m1AlphaOut C r + _ = _ at this
    linarith
  have w3 : walkAngle C (deg3Idx C rL) (n + 3) =
      walkAngle C (deg3Idx C rL) (n + 2) + 2 * Real.pi / 3 - m1AlphaOut C r := by
    have hw := walkAngle_succ C (deg3Idx C rL) (n + 2)
    rw [show shiftVert C (deg3Idx C rL) (n + 2 + 1) = deg3Idx C r from e3, hpa] at hw
    linarith
  refine ⟨e3, e4, e2, w3, ?_⟩
  have hd : (unitNbs M.X (C.poly.v (shiftVert C (deg3Idx C rL) (n + 3 + 1)))).card = 3 := by
    change (unitNbs M.X (C.poly.v (intVert C rL (n + 4)))).card = 3
    rw [e4]; exact deg3Idx_deg C _
  have hw := bdFirstIn_prev_frame (C := C) (deg3Idx C rL) (n + 3) hd
  change bdFirstInNb M.X C (intVert C rL (n + 4)) =
    C.poly.v (intVert C rL (n + 4)) + uVec (walkAngle C (deg3Idx C rL) (n + 3) +
      Real.pi - bdBetaIn M.X C (intVert C rL (n + 4))) at hw
  rw [e4, w3] at hw
  rw [m1ActualB, hw, e4]
  congr 2
  unfold m1Delta m1BetaIn
  ring

/-- The left artificial next point has exactly the actual opposite neighbor as apex. -/
theorem m1_left_fake_apex {pB wB : Plane} {θ dm : ℝ}
    (hw : wB = pB + uVec (θ + 2 * Real.pi / 3 - dm)) :
    qInt pB (pB + uVec (θ + Real.pi / 3 - dm)) = wB := by
  rw [qInt_eq_add_uVec_left (show
    (pB + uVec (θ + Real.pi / 3 - dm)) - pB = uVec (θ + Real.pi / 3 - dm) by abel), hw]
  congr 2
  ring

noncomputable def cornerUpperL_gen (C : OuterBoundary M.X) (rL : Fin (numIntervals C))
    (n : ℕ) : Finset Plane :=
  (apexUpper C rL (n + 1)).erase (m1ActualB C (cycNext (numIntervals_pos C) rL))

noncomputable def cornerUpperR_gen (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    Finset Plane := (apexUpper C r 0).erase (m1ActualA C r)

def M1BrokenL_gen (C : OuterBoundary M.X) (rL : Fin (numIntervals C)) (n : ℕ) : Prop :=
  (cornerUpperL_gen C rL n).card ≤ 1 ∨
    ((cornerUpperL_gen C rL n).card = 2 ∧
      ¬ Disjoint (apexUpper C rL n) (cornerUpperL_gen C rL n))

def M1BrokenR_gen (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop :=
  (cornerUpperR_gen C r).card ≤ 1 ∨
    ((cornerUpperR_gen C r).card = 2 ∧
      ¬ Disjoint (cornerUpperR_gen C r) (apexUpper C r 1))

theorem cornerUpperL_gen_sector {rL r : Fin (numIntervals C)} {n : ℕ}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : IsM1Edge C r)
    (htri : isTriEdge M.X C (C.poly.prev (deg3Idx C r))) (hlenL : intLen C rL = n + 3)
    (hB : CleanAt C rL (n + 1)) (hdm : m1Delta C r ≤ Real.pi / 3) :
    ∀ u ∈ cornerUpperL_gen C rL n, ∃ α : ℝ,
      u = intApex C rL (n + 2) + uVec (walkAngle C (deg3Idx C rL) (n + 2) + α) ∧
      0 ≤ α ∧ α ≤ Real.pi ∧
      Real.pi / 3 - m1Delta C r ≤ α ∧ α ≤ 2 * Real.pi / 3 + intConc C rL (n + 1) ∧
      (m1AlphaOut C r ≤ 2 * Real.pi / 3 → Real.pi - m1AlphaOut C r - m1Delta C r ≤ α) := by
  intro u hu
  have hpi := Real.pi_pos
  obtain ⟨e3, e4, e2, w3, hwB⟩ := m1_left_frame_gen hr h htri hlenL
  obtain ⟨_, hbX, _, hpBqA, _, hqsep, hba, _, hdm0, hba_hi, _⟩ := m1_actual_geometry h
  have hqA_eq : m1ActualA C r = intApex C rL (n + 2) := by
    rw [m1_actualA_eq_apex htri]
    unfold m1ApexL intApex; rw [e2, ← e3]
  rw [hqA_eq] at hqsep
  rw [hqA_eq, ← e4] at hpBqA
  change u ∈ (apexUpper C rL (n + 1)).erase (m1ActualB C (cycNext (numIntervals_pos C) rL)) at hu
  rw [hr] at hu
  obtain ⟨hu_qB, hu_up⟩ := Finset.mem_erase.mp hu
  obtain ⟨hunb, hunot⟩ := Finset.mem_sdiff.mp hu_up
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hunot
  obtain ⟨hu_pL, hu_pA, hu_qL, -⟩ := hunot
  obtain ⟨huX, hdu⟩ := Finset.mem_filter.mp hunb
  have hτ0 := cleanAt_conc_nonneg hB
  have hτ1 := intConc_le_two_pi_div_three C rL (n + 1)
  have hc : intConc C rL (n + 1) =
      walkAngle C (deg3Idx C rL) (n + 1) - walkAngle C (deg3Idx C rL) (n + 2) :=
    intConc_eq_walkAngle_sub C rL (n + 1)
  have he1 : C.poly.v (intVert C rL (n + 2)) - C.poly.v (intVert C rL (n + 1)) =
      uVec (walkAngle C (deg3Idx C rL) (n + 1)) := edge_uVec_eq C (deg3Idx C rL) (n + 1)
  have he2 : C.poly.v (intVert C rL (n + 3)) - C.poly.v (intVert C rL (n + 2)) =
      uVec (walkAngle C (deg3Idx C rL) (n + 2)) := edge_uVec_eq C (deg3Idx C rL) (n + 2)
  have he3 : C.poly.v (intVert C rL (n + 4)) - C.poly.v (intVert C rL (n + 3)) =
      uVec (walkAngle C (deg3Idx C rL) (n + 2) + 2 * Real.pi / 3 - m1AlphaOut C r) := by
    rw [← w3]; exact edge_uVec_eq C (deg3Idx C rL) (n + 3)
  set θ := walkAngle C (deg3Idx C rL) (n + 2) with hθ
  set θL := walkAngle C (deg3Idx C rL) (n + 1) with hθL
  set pLL := C.poly.v (intVert C rL (n + 1)) with hpLL
  set pL := C.poly.v (intVert C rL (n + 2)) with hpL
  set pA := C.poly.v (intVert C rL (n + 3)) with hpA
  set pB := C.poly.v (intVert C rL (n + 4)) with hpB
  set pN := pB + uVec (θ + Real.pi / 3 - m1Delta C r) with hpN
  set ba := m1AlphaOut C r with hba_def
  set dm1 := m1Delta C r with hdm_def
  have hq_def : intApex C rL (n + 2) = qInt pL pA := rfl
  have he4 : pN - pB = uVec (θ + Real.pi / 3 - dm1) := by dsimp only [pN, dm1]; abel
  have hqB_def : m1ActualB C r = qInt pB pN := (m1_left_fake_apex hwB).symm
  have hqL_def : intApex C rL (n + 1) = qInt pLL pL := rfl
  set q := intApex C rL (n + 2) with hq
  have hq_R : q = pA + uVec (θ + 2 * Real.pi / 3) := by
    rw [hq_def]; exact qInt_eq_add_uVec_right he2
  have hq_L : q = pL + uVec (θ + Real.pi / 3) := by
    rw [hq_def]; exact qInt_eq_add_uVec_left he2
  have hqLL : intApex C rL (n + 1) = pL + uVec (θL + 2 * Real.pi / 3) := by
    rw [hqL_def]; exact qInt_eq_add_uVec_right he1
  obtain ⟨hpLrep, hpArep⟩ := base_eq_apex_add_uVec he2
  rw [← hq_def] at hpLrep hpArep
  have hpB' : pB = pA + uVec (θ + 2 * Real.pi / 3 - ba) := by rw [← he3]; abel
  obtain ⟨a, ha_lo, ha_hi, hrep⟩ := exists_local_uVec_angle θ hdu
  have hpA' : pA = q + uVec (θ + -(Real.pi / 3)) := by rw [← sub_eq_add_neg]; exact hpArep
  have hsepA : 1 ≤ dist (q + uVec (θ + a)) (q + uVec (θ + -(Real.pi / 3))) := by
    rw [← hrep, ← hpA']; exact M.hX huX (C.mem_X _) hu_pA
  have hsepL : 1 ≤ dist (q + uVec (θ + a)) (q + uVec (θ + 4 * Real.pi / 3)) := by
    rw [← hrep, ← hpLrep]; exact M.hX huX (C.mem_X _) hu_pL
  have ha0 : 0 ≤ a := by
    rcases lt_trichotomy a (-(Real.pi / 3)) with hlt | heq | hgt
    · have hsep := upper_angle_sep_pi_div_three (q := q) (θ := θ) hlt (by linarith) hsepA
      linarith
    · exact absurd (by rw [hrep, hpA', heq]) hu_pA
    · have hsep := upper_angle_sep_pi_div_three (q := q) (θ := θ) hgt (by linarith)
        (by rw [dist_comm]; exact hsepA)
      linarith
  have hapi : a ≤ Real.pi := by
    rcases lt_trichotomy a (4 * Real.pi / 3) with hlt | heq | hgt
    · have hsep := upper_angle_sep_pi_div_three (q := q) (θ := θ) hlt (by linarith) hsepL
      linarith
    · exact absurd (by rw [hrep, hpLrep, heq]) hu_pL
    · have hsep := upper_angle_sep_pi_div_three (q := q) (θ := θ) hgt (by linarith)
        (by rw [dist_comm]; exact hsepL)
      linarith
  -- upper bound from the flanking apex `q_{a-2}`
  have hup : a ≤ 2 * Real.pi / 3 + intConc C rL (n + 1) := by
    have hsepQ : 1 ≤ dist u (intApex C rL (n + 1)) := M.hX huX (intApex_mem hB.2.2) hu_qL
    rw [hrep, hq_L, hqLL] at hsepQ
    have hle := apex_neighbor_le_alphaL (p := pL) (α_L := θL + 2 * Real.pi / 3)
      (α_R := θ + Real.pi / 3) (b := θ + a) (by linarith) (by linarith) (by linarith)
      (by linarith) hsepQ
    linarith
  -- lower bound `2π/3 - ba` from the corner vertex `p_b`
  have hu_pB : u ≠ pB := fun hEq => hpBqA (by rw [← hEq]; rw [dist_comm]; exact hdu)
  have hlo : 2 * Real.pi / 3 - ba ≤ a := by
    have hsepB : 1 ≤ dist u pB := M.hX huX (C.mem_X _) hu_pB
    rw [hrep, hq_R, hpB'] at hsepB
    have hge := apex_neighbor_ge_alphaR (p := pA) (α_L := θ + 2 * Real.pi / 3)
      (α_R := θ + 2 * Real.pi / 3 - ba) (a := θ + a) (by linarith) (by linarith) (by linarith)
      (by linarith) hsepB
    linarith
  -- the `M1` bound from the opposite corner apex `q_b`
  have hw_ge : 1 ≤ dist (qInt pL pA + uVec (θ + a)) (qInt pB pN) := by
    rw [← hq_def, ← hqB_def, ← hrep]
    exact M.hX huX hbX hu_qB
  have hm1 := outer_m1_w1_angle_ge_all he2 he3 he4 hba hba_hi hdm0 hdm ha0 hlo
    (by rw [← hq_def, ← hqB_def]; exact hqsep) hw_ge
  exact ⟨a, hrep, ha0, hapi, hm1.1, hup, hm1.2⟩

set_option maxHeartbeats 400000 in
/-- The right frame uses only its own incident triangular edge. -/
theorem m1_right_frame_gen (h : IsM1Edge C r)
    (ht : isTriEdge M.X C (deg3Idx C (cycNext (numIntervals_pos C) r))) :
    intVert C r 1 = deg3Idx C (cycNext (numIntervals_pos C) r) ∧
    C.poly.next (deg3Idx C (cycNext (numIntervals_pos C) r)) = intVert C r 2 ∧
    C.poly.v (intVert C r 1) - C.poly.v (deg3Idx C r) =
      uVec (walkAngle C (deg3Idx C r) 1 - 2 * Real.pi / 3 + m1BetaIn C r) ∧
    m1ActualA C r = C.poly.v (deg3Idx C r) +
      uVec (walkAngle C (deg3Idx C r) 1 + Real.pi / 3 + m1Delta C r) := by
  have e1 : intVert C r 1 = deg3Idx C (cycNext (numIntervals_pos C) r) := by
    have h1 := intVert_last C r
    rw [h.1] at h1; exact h1
  have e2 : C.poly.next (deg3Idx C (cycNext (numIntervals_pos C) r)) = intVert C r 2 := by
    rw [← e1]; exact intVert_next C r 1
  have hα := bdAlphaOut_eq_pi_div_three_of_isTri M.hX C _ (deg3Idx_deg C _).ge ht
  have hpb : C.poly.polyAngle (deg3Idx C (cycNext (numIntervals_pos C) r)) =
      Real.pi / 3 + m1BetaIn C r := by
    have := (bdDeg3_angle_eq M.hX C _ (deg3Idx_deg C (cycNext (numIntervals_pos C) r))).2
    change _ + m1BetaIn C r = _ at this
    linarith
  have hw := walkAngle_succ C (deg3Idx C r) 0
  rw [show shiftVert C (deg3Idx C r) (0 + 1) =
    deg3Idx C (cycNext (numIntervals_pos C) r) from e1, hpb] at hw
  have w0 : walkAngle C (deg3Idx C r) 0 =
      walkAngle C (deg3Idx C r) 1 - 2 * Real.pi / 3 + m1BetaIn C r := by linarith
  have he0 : C.poly.v (intVert C r 1) - C.poly.v (deg3Idx C r) =
      uVec (walkAngle C (deg3Idx C r) 0) := by
    have h0 := edge_uVec_eq C (deg3Idx C r) 0
    rw [shiftVert_zero] at h0
    exact h0
  have hdA := (Finset.mem_filter.mp (m1_actual_neighbors (C := C) (r := r)).1).2
  have hrep : m1ActualA C r = C.poly.v (deg3Idx C r) +
      uVec (walkAngle C (deg3Idx C r) 0 + m1AlphaOut C r) := by
    have h0 := bdNb_eq_add_uVec C (deg3Idx C r) 0 (u := m1ActualA C r)
      (show dist (C.poly.v (shiftVert C (deg3Idx C r) 0)) (m1ActualA C r) = 1 by
        rw [shiftVert_zero]; exact hdA)
    dsimp only at h0
    rw [← shiftVert_next, shiftVert_zero] at h0
    exact h0
  refine ⟨e1, e2, by rw [he0, w0], ?_⟩
  rw [hrep, w0]
  congr 2
  unfold m1Delta
  ring

/-- The artificial previous point has exactly the actual left third neighbor as apex. -/
theorem m1_right_fake_apex {pA wA : Plane} {φ dm : ℝ}
    (hw : wA = pA + uVec (φ + Real.pi / 3 + dm)) :
    qInt (pA - uVec (φ - Real.pi / 3 + dm)) pA = wA := by
  rw [qInt_eq_add_uVec_right (show
    pA - (pA - uVec (φ - Real.pi / 3 + dm)) = uVec (φ - Real.pi / 3 + dm) by abel), hw]
  congr 2
  ring

theorem cornerUpperR_gen_sector {r : Fin (numIntervals C)} (h : IsM1Edge C r)
    (htri : isTriEdge M.X C (deg3Idx C (cycNext (numIntervals_pos C) r)))
    (hB : CleanAt C r 1) (hdm : m1Delta C r ≤ Real.pi / 3) :
    ∀ u ∈ cornerUpperR_gen C r, ∃ γ : ℝ,
      u = intApex C r 1 + uVec (walkAngle C (deg3Idx C r) 1 + γ) ∧
      0 ≤ γ ∧ γ ≤ Real.pi ∧
      Real.pi / 3 - intConc C r 1 ≤ γ ∧ γ ≤ 2 * Real.pi / 3 + m1Delta C r ∧
      (m1BetaIn C r ≤ 2 * Real.pi / 3 → γ ≤ m1BetaIn C r + m1Delta C r) := by
  intro u hu
  have hpi := Real.pi_pos
  obtain ⟨e1, e2, he0, hwA⟩ := m1_right_frame_gen h htri
  obtain ⟨haX, _, hpAqB, _, _, hqsep, _, hbb, hdm0, _, hbb_hi⟩ := m1_actual_geometry h
  have hqB_eq : m1ActualB C r = intApex C r 1 := by
    rw [m1_actualB_eq_apex htri]
    unfold m1ApexR intApex; rw [e2, ← e1]
  rw [hqB_eq] at hqsep hpAqB
  obtain ⟨hu_qA, hu_up⟩ := Finset.mem_erase.mp hu
  obtain ⟨hunb, hunot⟩ := Finset.mem_sdiff.mp hu_up
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hunot
  obtain ⟨hu_pB, hu_pN, -, hu_qR⟩ := hunot
  obtain ⟨huX, hdu⟩ := Finset.mem_filter.mp hunb
  have hτ0 := cleanAt_conc_nonneg hB
  have hτ1 := intConc_le_two_pi_div_three C r 1
  have hc : intConc C r 1 = walkAngle C (deg3Idx C r) 1 - walkAngle C (deg3Idx C r) 2 :=
    intConc_eq_walkAngle_sub C r 1
  have he1 : C.poly.v (intVert C r 2) - C.poly.v (intVert C r 1) =
      uVec (walkAngle C (deg3Idx C r) 1) := edge_uVec_eq C (deg3Idx C r) 1
  have he2 : C.poly.v (intVert C r 3) - C.poly.v (intVert C r 2) =
      uVec (walkAngle C (deg3Idx C r) 2) := edge_uVec_eq C (deg3Idx C r) 2
  set φ := walkAngle C (deg3Idx C r) 1 with hφ
  set φR := walkAngle C (deg3Idx C r) 2 with hφR
  set pA := C.poly.v (deg3Idx C r) with hpA
  set pPrev := pA - uVec (φ - Real.pi / 3 + m1Delta C r) with hpPrev
  set pB := C.poly.v (intVert C r 1) with hpB
  set pN := C.poly.v (intVert C r 2) with hpN
  set pNN := C.poly.v (intVert C r 3) with hpNN
  set bb := m1BetaIn C r with hbb_def
  set dm1 := m1Delta C r with hdm_def
  have hq_def : intApex C r 1 = qInt pB pN := rfl
  have hqR_def : intApex C r 2 = qInt pN pNN := rfl
  have hem : pA - pPrev = uVec (φ - Real.pi / 3 + dm1) := by dsimp only [pPrev, dm1]; abel
  have hqA_def : m1ActualA C r = qInt pPrev pA := (m1_right_fake_apex hwA).symm
  set q := intApex C r 1 with hq
  have hq_R : q = pN + uVec (φ + 2 * Real.pi / 3) := by
    rw [hq_def]; exact qInt_eq_add_uVec_right he1
  have hq_L : q = pB + uVec (φ + Real.pi / 3) := by
    rw [hq_def]; exact qInt_eq_add_uVec_left he1
  have hqRR : intApex C r 2 = pN + uVec (φR + Real.pi / 3) := by
    rw [hqR_def]; exact qInt_eq_add_uVec_left he2
  obtain ⟨hpBrep, hpNrep⟩ := base_eq_apex_add_uVec he1
  rw [← hq_def] at hpBrep hpNrep
  have hpA' : pA = pB + uVec (φ + Real.pi / 3 + bb) := by
    have hx : φ + Real.pi / 3 + bb = (φ - 2 * Real.pi / 3 + bb) + Real.pi := by ring
    rw [hx, uVec_shift_pi, ← he0]; abel
  obtain ⟨a, ha_lo, ha_hi, hrep⟩ := exists_local_uVec_angle φ hdu
  have hpN' : pN = q + uVec (φ + -(Real.pi / 3)) := by rw [← sub_eq_add_neg]; exact hpNrep
  have hsepN : 1 ≤ dist (q + uVec (φ + a)) (q + uVec (φ + -(Real.pi / 3))) := by
    rw [← hrep, ← hpN']; exact M.hX huX (C.mem_X _) hu_pN
  have hsepB : 1 ≤ dist (q + uVec (φ + a)) (q + uVec (φ + 4 * Real.pi / 3)) := by
    rw [← hrep, ← hpBrep]; exact M.hX huX (C.mem_X _) hu_pB
  have ha0 : 0 ≤ a := by
    rcases lt_trichotomy a (-(Real.pi / 3)) with hlt | heq | hgt
    · have hsep := upper_angle_sep_pi_div_three (q := q) (θ := φ) hlt (by linarith) hsepN
      linarith
    · exact absurd (by rw [hrep, hpN', heq]) hu_pN
    · have hsep := upper_angle_sep_pi_div_three (q := q) (θ := φ) hgt (by linarith)
        (by rw [dist_comm]; exact hsepN)
      linarith
  have hapi : a ≤ Real.pi := by
    rcases lt_trichotomy a (4 * Real.pi / 3) with hlt | heq | hgt
    · have hsep := upper_angle_sep_pi_div_three (q := q) (θ := φ) hlt (by linarith) hsepB
      linarith
    · exact absurd (by rw [hrep, hpBrep, heq]) hu_pB
    · have hsep := upper_angle_sep_pi_div_three (q := q) (θ := φ) hgt (by linarith)
        (by rw [dist_comm]; exact hsepB)
      linarith
  -- lower bound from the flanking apex `q_{b+1}`
  have hlo : Real.pi / 3 - intConc C r 1 ≤ a := by
    have hsepQ : 1 ≤ dist u (intApex C r 2) := M.hX huX (intApex_mem hB.2.1) hu_qR
    rw [hrep, hq_R, hqRR] at hsepQ
    have hge := apex_neighbor_ge_alphaR (p := pN) (α_L := φ + 2 * Real.pi / 3)
      (α_R := φR + Real.pi / 3) (a := φ + a) (by linarith) (by linarith) (by linarith)
      (by linarith) hsepQ
    linarith
  -- upper bound `π/3 + bb` from the corner vertex `p_a`
  have hu_pA : u ≠ pA := fun hEq => hpAqB (by rw [← hEq]; rw [dist_comm]; exact hdu)
  have hup : a ≤ Real.pi / 3 + bb := by
    have hsepA : 1 ≤ dist u pA := M.hX huX (C.mem_X _) hu_pA
    rw [hrep, hq_L, hpA'] at hsepA
    have hle := apex_neighbor_le_alphaL (p := pB) (α_L := φ + Real.pi / 3 + bb)
      (α_R := φ + Real.pi / 3) (b := φ + a) (by linarith) (by linarith) (by linarith)
      (by linarith) hsepA
    linarith
  -- the mirrored `M1` bound from the opposite corner apex `q_{a-1}`
  have hw_ge : 1 ≤ dist (qInt pB pN + uVec (φ + a)) (qInt pPrev pA) := by
    rw [← hq_def, ← hqA_def, ← hrep]
    exact M.hX huX haX hu_qA
  have hm1 := outer_m1_w1_angle_le_all hem he0 he1 hbb hbb_hi hdm0 hdm hapi hup
    (by rw [← hq_def, ← hqA_def, dist_comm]; exact hqsep) hw_ge
  exact ⟨a, hrep, ha0, hapi, hlo, hm1.1, hm1.2⟩

/-! ## Geometric M1 side allocation -/

/-! ## Unilateral corner bounds with the actual opposite third neighbor -/

theorem cornerUpperL_mem_X_gen {rL : Fin (numIntervals C)} {n : ℕ} {u : Plane}
    (hu : u ∈ cornerUpperL_gen C rL n) : u ∈ M.X :=
  apexUpper_mem_X (Finset.mem_erase.mp hu).2

theorem cornerUpperR_mem_X_gen {u : Plane}
    (hu : u ∈ cornerUpperR_gen C r) : u ∈ M.X :=
  apexUpper_mem_X (Finset.mem_erase.mp hu).2

theorem cornerUpperL_left_extreme_gen {rL r : Fin (numIntervals C)} {n : ℕ}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : IsM1Edge C r)
    (htri : isTriEdge M.X C (C.poly.prev (deg3Idx C r))) (hlenL : intLen C rL = n + 3)
    (hB : CleanAt C rL (n + 1)) (hdm : m1Delta C r ≤ Real.pi / 3)
    (h2 : 2 ≤ (cornerUpperL_gen C rL n).card) :
    ∃ t ∈ cornerUpperL_gen C rL n, ∃ a₁ : ℝ,
      t = intApex C rL (n + 2) + uVec (walkAngle C (deg3Idx C rL) (n + 2) + a₁) ∧
      2 * Real.pi / 3 - m1Delta C r ≤ a₁ ∧ a₁ ≤ 2 * Real.pi / 3 + intConc C rL (n + 1) ∧
      (m1AlphaOut C r ≤ 2 * Real.pi / 3 →
        4 * Real.pi / 3 - m1AlphaOut C r - m1Delta C r ≤ a₁) := by
  have hpi := Real.pi_pos
  obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp h2
  obtain ⟨a, hxr, ha0, haπ, ha_lo, ha_hi, ha_n⟩ := cornerUpperL_gen_sector hr h htri hlenL hB hdm x hx
  obtain ⟨b, hyr, hb0, hbπ, hb_lo, hb_hi, hb_n⟩ := cornerUpperL_gen_sector hr h htri hlenL hB hdm y hy
  have hd : 1 ≤ dist x y := M.hX (cornerUpperL_mem_X_gen hx) (cornerUpperL_mem_X_gen hy) hxy
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have hs := upper_angle_sep_pi_div_three (q := intApex C rL (n + 2))
      (θ := walkAngle C (deg3Idx C rL) (n + 2)) hlt (by linarith)
      (by rw [← hxr, ← hyr]; exact hd)
    exact ⟨y, hy, b, hyr, by linarith, hb_hi, fun hh => by linarith [ha_n hh]⟩
  · exact absurd (by rw [hxr, hyr, heq]) hxy
  · have hs := upper_angle_sep_pi_div_three (q := intApex C rL (n + 2))
      (θ := walkAngle C (deg3Idx C rL) (n + 2)) hgt (by linarith)
      (by rw [← hxr, ← hyr, dist_comm]; exact hd)
    exact ⟨x, hx, a, hxr, by linarith, ha_hi, fun hh => by linarith [hb_n hh]⟩

/-- **Free left corner pair:** the two last interior vertices `n + 1`, `n + 2` of the left flank
`rL` (`intLen C rL = n + 3`) are degree-4 tri-tri, the inner apex `q_{a-2}` and the corner apex
`q_{a-1}` each have `≥ 2` upper unit neighbors, and they share none (unmerged columns). -/

def M1FreeL_gen (C : OuterBoundary M.X) (rL : Fin (numIntervals C)) (n : ℕ) : Prop :=
  CleanAt C rL n ∧ CleanAt C rL (n + 1) ∧
  2 ≤ (apexUpper C rL n).card ∧ 2 ≤ (cornerUpperL_gen C rL n).card ∧
  Disjoint (apexUpper C rL n) (cornerUpperL_gen C rL n)

/-- **Left `M1` free-corner laws on `C` (lifts of `F_all`, `F_105` and the phase-shift law):**
with `tL2 = intConc C rL n`, `tL1 = intConc C rL (n + 1)`,
* `arccos (5/6) ≤ dm1 + tL2 + tL1` for EVERY corner shape (`F_all > 33.5°`),
* `π/3 ≤ dm1 + 2 tL1 + tL2`,
* if `ba ≤ 7π/12` (`105°`): `7π/30 = 42° ≤ dm1 + tL2 + tL1` (`F_105`) and
  `5π/12 = 75° ≤ dm1 + 2 tL1 + tL2`. -/

theorem m1_left_free_bounds_gen {rL r : Fin (numIntervals C)} {n : ℕ}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : IsM1Edge C r)
    (htri : isTriEdge M.X C (C.poly.prev (deg3Idx C r))) (hlenL : intLen C rL = n + 3)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hF : M1FreeL_gen C rL n) :
    Real.arccos (5 / 6) ≤ m1Delta C r + (intConc C rL n + intConc C rL (n + 1)) ∧
    Real.pi / 3 ≤ m1Delta C r + 2 * intConc C rL (n + 1) + intConc C rL n ∧
    (m1AlphaOut C r ≤ 7 * Real.pi / 12 →
      7 * Real.pi / 30 ≤ m1Delta C r + (intConc C rL n + intConc C rL (n + 1)) ∧
      5 * Real.pi / 12 ≤ m1Delta C r + 2 * intConc C rL (n + 1) + intConc C rL n) := by
  obtain ⟨hA, hB, h2L, h2R, hdisj⟩ := hF
  have hpi := Real.pi_pos
  have hdm0 := h.m1Delta_nonneg
  obtain ⟨s, hs, -, -, a₀, -, hsr, -, ⟨ha₀_lo, ha₀_hi⟩, -⟩ := apexUpper_two_extremes hA hB h2L
  obtain ⟨t, ht, a₁, htr, ha₁_lo, ha₁_hi, ha₁_n⟩ :=
    cornerUpperL_left_extreme_gen hr h htri hlenL hB hdm h2R
  have hst : s ≠ t := fun hEq => Finset.disjoint_left.mp hdisj hs (hEq ▸ ht)
  have hτ0 := cleanAt_conc_nonneg hA
  have hτ1 := cleanAt_conc_nonneg hB
  have hτ1' := intConc_le_two_pi_div_three C rL (n + 1)
  have hcM := intConc_eq_walkAngle_sub C rL (n + 1)
  have heL := edge_uVec_eq C (deg3Idx C rL) (n + 1)
  have heR := edge_uVec_eq C (deg3Idx C rL) (n + 2)
  have hθ : walkAngle C (deg3Idx C rL) (n + 2) =
      walkAngle C (deg3Idx C rL) (n + 1) - intConc C rL (n + 1) := by rw [hcM]; ring
  have hd : 1 ≤ dist s t := M.hX (apexUpper_mem_X hs) (cornerUpperL_mem_X_gen ht) hst
  rw [hsr, htr, hθ] at hd
  rw [hθ] at heR
  have hall := outer_free_tri4_arccos heL heR hτ0 hτ1 hdm0 ha₀_lo ha₀_hi ha₁_lo ha₁_hi hd
  have hps := outer_phase_shift_unmerged heL heR hτ1 hτ1' ha₀_lo ha₁_hi hd
  refine ⟨by linarith, by linarith, fun h105 => ?_⟩
  have ha₁_n' := ha₁_n (by linarith)
  have hd' := hd
  rw [show walkAngle C (deg3Idx C rL) (n + 1) - intConc C rL (n + 1) + a₁ =
    walkAngle C (deg3Idx C rL) (n + 1) + (a₁ - intConc C rL (n + 1)) by ring] at hd'
  have h420 := outer_m1_q_ext2_ge_420 (b := a₁ - intConc C rL (n + 1)) heL heR hdm0 hτ1 hτ0
    ha₀_lo ha₀_hi (by linarith) (by linarith) hd'
  exact ⟨by linarith, by linarith⟩

/-- **Left `M1` `1τ` laws on `C` (lifts of `B_all`, `B_105`):** a free corner pair preceded by a
free pair two vertices to the left (`FreePairAt C rL k`, `intLen C rL = k + 5`) gives, on the four
last interior concavities `t4 = intConc k, …, t1 = intConc (k + 3)`,
* `π/3 = 60° ≤ dm1 + t1 + t2 + t3 + t4` for EVERY corner shape (`B_all ≥ 59.5°`),
* `3π/8 = 67.5° ≤ dm1 + t1 + t2 + t3 + t4` if `ba ≤ 7π/12` (`B_105 ≥ 67.2°`,
  `GeomPentagon.m1_1tau_bb_le_105_ge_675`),
* `arccos (5/6) ≤ t2 + t3 + t4` (the flank's own reserved free-pair credit). -/

theorem m1_left_oneTau_bounds_gen {rL r : Fin (numIntervals C)} {k : ℕ}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : IsM1Edge C r)
    (htri : isTriEdge M.X C (C.poly.prev (deg3Idx C r))) (hlenL : intLen C rL = k + 5)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hF : M1FreeL_gen C rL (k + 2)) (hP : FreePairAt C rL k) :
    Real.pi / 3 ≤ m1Delta C r +
      (intConc C rL k + intConc C rL (k + 1) + intConc C rL (k + 2) + intConc C rL (k + 3)) ∧
    (m1AlphaOut C r ≤ 7 * Real.pi / 12 → 3 * Real.pi / 8 ≤ m1Delta C r +
      (intConc C rL k + intConc C rL (k + 1) + intConc C rL (k + 2) + intConc C rL (k + 3))) ∧
    Real.arccos (5 / 6) ≤ intConc C rL k + intConc C rL (k + 1) + intConc C rL (k + 2) := by
  obtain ⟨hA0, hA1, hA2, h2a, h2b, hdj⟩ := hP
  obtain ⟨harc, hhalf⟩ := freePair_conc_ge hA0 hA1 hA2 h2a h2b hdj
  have hdm0 := h.m1Delta_nonneg
  have h0 := cleanAt_conc_nonneg hA0
  have h3 : 0 ≤ intConc C rL (k + 3) := cleanAt_conc_nonneg hF.2.1
  obtain ⟨-, hps, h105⟩ := m1_left_free_bounds_gen hr h htri (n := k + 2) (by omega) hdm hF
  have hps' : Real.pi / 3 ≤ m1Delta C r + 2 * intConc C rL (k + 3) + intConc C rL (k + 2) := hps
  refine ⟨by linarith, fun hba => ?_, harc⟩
  have h75 : 5 * Real.pi / 12 ≤ m1Delta C r + 2 * intConc C rL (k + 3) + intConc C rL (k + 2) :=
    (h105 hba).2
  exact m1_1tau_bb_le_105_ge_675 hdm0 h3 (cleanAt_conc_nonneg hA2) (cleanAt_conc_nonneg hA1) h0
    (by linarith) (by linarith) |> fun hh => by linarith

/-! ### 1.3 The right corner apex column (frame of the `M1` interval itself) -/

/-- Heading of the boundary edge ENTERING vertex `i`: there is `θ₀` with
`v i - v (prev i) = uVec θ₀` and `v (next i) - v i = uVec (θ₀ + (π - polyAngle i))`. -/

theorem cornerUpperR_right_extreme_gen {r : Fin (numIntervals C)} (h : IsM1Edge C r)
    (htri : isTriEdge M.X C (deg3Idx C (cycNext (numIntervals_pos C) r)))
    (hB : CleanAt C r 1) (hdm : m1Delta C r ≤ Real.pi / 3)
    (h2 : 2 ≤ (cornerUpperR_gen C r).card) :
    ∃ s ∈ cornerUpperR_gen C r, ∃ γ₀ : ℝ,
      s = intApex C r 1 + uVec (walkAngle C (deg3Idx C r) 1 + γ₀) ∧
      Real.pi / 3 - intConc C r 1 ≤ γ₀ ∧ γ₀ ≤ Real.pi / 3 + m1Delta C r ∧
      (m1BetaIn C r ≤ 2 * Real.pi / 3 → γ₀ ≤ m1BetaIn C r + m1Delta C r - Real.pi / 3) := by
  have hpi := Real.pi_pos
  obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp h2
  obtain ⟨a, hxr, ha0, haπ, ha_lo, ha_hi, ha_n⟩ := cornerUpperR_gen_sector h htri hB hdm x hx
  obtain ⟨b, hyr, hb0, hbπ, hb_lo, hb_hi, hb_n⟩ := cornerUpperR_gen_sector h htri hB hdm y hy
  have hd : 1 ≤ dist x y := M.hX (cornerUpperR_mem_X_gen hx) (cornerUpperR_mem_X_gen hy) hxy
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have hs := upper_angle_sep_pi_div_three (q := intApex C r 1)
      (θ := walkAngle C (deg3Idx C r) 1) hlt (by linarith)
      (by rw [← hxr, ← hyr]; exact hd)
    exact ⟨x, hx, a, hxr, ha_lo, by linarith, fun hh => by linarith [hb_n hh]⟩
  · exact absurd (by rw [hxr, hyr, heq]) hxy
  · have hs := upper_angle_sep_pi_div_three (q := intApex C r 1)
      (θ := walkAngle C (deg3Idx C r) 1) hgt (by linarith)
      (by rw [← hxr, ← hyr, dist_comm]; exact hd)
    exact ⟨y, hy, b, hyr, hb_lo, by linarith, fun hh => by linarith [ha_n hh]⟩

/-- **Free right corner pair** (frame of the `M1` interval `r`): the two first interior vertices of
the right flank (`intVert C r 2`, `intVert C r 3`) are degree-4 tri-tri, the corner apex `q_b` and
the inner apex `q_{b+1}` each have `≥ 2` upper unit neighbors, and they share none. -/

def M1FreeR_gen (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop :=
  CleanAt C r 1 ∧ CleanAt C r 2 ∧
  2 ≤ (cornerUpperR_gen C r).card ∧ 2 ≤ (apexUpper C r 1).card ∧
  Disjoint (cornerUpperR_gen C r) (apexUpper C r 1)

/-- **Right `M1` free-corner laws on `C`** (mirror of `m1_left_free_bounds_gen`): with
`tR1 = intConc C r 1`, `tR2 = intConc C r 2`,
* `arccos (5/6) ≤ dm1 + tR1 + tR2`, `π/3 ≤ dm1 + 2 tR1 + tR2` for EVERY corner shape,
* if `bb ≤ 7π/12`: `7π/30 ≤ dm1 + tR1 + tR2` and `5π/12 ≤ dm1 + 2 tR1 + tR2`. -/

theorem m1_right_free_bounds_gen {r : Fin (numIntervals C)} (h : IsM1Edge C r)
    (htri : isTriEdge M.X C (deg3Idx C (cycNext (numIntervals_pos C) r)))
    (hdm : m1Delta C r ≤ Real.pi / 3) (hF : M1FreeR_gen C r) :
    Real.arccos (5 / 6) ≤ m1Delta C r + (intConc C r 1 + intConc C r 2) ∧
    Real.pi / 3 ≤ m1Delta C r + 2 * intConc C r 1 + intConc C r 2 ∧
    (m1BetaIn C r ≤ 7 * Real.pi / 12 →
      7 * Real.pi / 30 ≤ m1Delta C r + (intConc C r 1 + intConc C r 2) ∧
      5 * Real.pi / 12 ≤ m1Delta C r + 2 * intConc C r 1 + intConc C r 2) := by
  obtain ⟨hA, hB, h2L, h2R, hdisj⟩ := hF
  have hpi := Real.pi_pos
  have hdm0 := h.m1Delta_nonneg
  obtain ⟨s, hs, γ₀, hsr, hγ_lo, hγ_hi, hγ_n⟩ := cornerUpperR_right_extreme_gen h htri hA hdm h2L
  obtain ⟨-, -, t, ht, -, a₁, -, htr, -, ⟨ha₁_lo, ha₁_hi⟩⟩ := apexUpper_two_extremes hA hB h2R
  have hst : s ≠ t := fun hEq => Finset.disjoint_left.mp hdisj hs (hEq ▸ ht)
  have hτ1 := cleanAt_conc_nonneg hA
  have hτ2 := cleanAt_conc_nonneg hB
  have hτ1' := intConc_le_two_pi_div_three C r 1
  have hcM := intConc_eq_walkAngle_sub C r 1
  have heL := edge_uVec_eq C (deg3Idx C r) 1
  have heR := edge_uVec_eq C (deg3Idx C r) 2
  have hθ : walkAngle C (deg3Idx C r) 2 = walkAngle C (deg3Idx C r) 1 - intConc C r 1 := by
    rw [hcM]; ring
  have hd : 1 ≤ dist s t := M.hX (cornerUpperR_mem_X_gen hs) (apexUpper_mem_X ht) hst
  rw [hsr, htr, hθ] at hd
  rw [hθ] at heR
  have hall := outer_free_tri4_arccos heL heR hdm0 hτ1 hτ2 hγ_lo hγ_hi ha₁_lo ha₁_hi hd
  have hps := outer_phase_shift_unmerged heL heR hτ1 hτ1' hγ_lo ha₁_hi hd
  refine ⟨by linarith, by linarith, fun h105 => ?_⟩
  have hγ_n' := hγ_n (by linarith)
  have h420 := outer_m1_q_ext2_ge_420_mirror heL heR hdm0 hτ1 hτ2 hγ_lo (by linarith)
    ha₁_lo ha₁_hi hd
  exact ⟨by linarith, by linarith⟩

/-- **Right `M1` `1τ` laws on `C`** (mirror of `m1_left_oneTau_bounds_gen`): a free corner pair
followed by a free pair two vertices to the right (`FreePairAt C r 2`) gives, on the four first
concavities `t1 = intConc C r 1, …, t4 = intConc C r 4` of the right flank,
`π/3 ≤ dm1 + t1 + t2 + t3 + t4`, `3π/8 ≤ dm1 + t1 + t2 + t3 + t4` if `bb ≤ 7π/12`, and
`arccos (5/6) ≤ t2 + t3 + t4`. -/

theorem m1_right_oneTau_bounds_gen {r : Fin (numIntervals C)} (h : IsM1Edge C r)
    (htri : isTriEdge M.X C (deg3Idx C (cycNext (numIntervals_pos C) r)))
    (hdm : m1Delta C r ≤ Real.pi / 3) (hF : M1FreeR_gen C r) (hP : FreePairAt C r 2) :
    Real.pi / 3 ≤ m1Delta C r +
      (intConc C r 1 + intConc C r 2 + intConc C r 3 + intConc C r 4) ∧
    (m1BetaIn C r ≤ 7 * Real.pi / 12 → 3 * Real.pi / 8 ≤ m1Delta C r +
      (intConc C r 1 + intConc C r 2 + intConc C r 3 + intConc C r 4)) ∧
    Real.arccos (5 / 6) ≤ intConc C r 2 + intConc C r 3 + intConc C r 4 := by
  obtain ⟨hA2, hA3, hA4, h2a, h2b, hdj⟩ := hP
  obtain ⟨harc, hhalf⟩ := freePair_conc_ge hA2 hA3 hA4 h2a h2b hdj
  have hdm0 := h.m1Delta_nonneg
  have h1 : 0 ≤ intConc C r 1 := cleanAt_conc_nonneg hF.1
  have h2 : 0 ≤ intConc C r 2 := cleanAt_conc_nonneg hA2
  have h3 : 0 ≤ intConc C r 3 := cleanAt_conc_nonneg hA3
  have h4 : 0 ≤ intConc C r 4 := cleanAt_conc_nonneg hA4
  obtain ⟨-, hps, h105⟩ := m1_right_free_bounds_gen h htri hdm hF
  refine ⟨by linarith, fun hbb => ?_, harc⟩
  have h75 := (h105 hbb).2
  linarith

/-! ### 1.4 Transport to the right flank's own frame -/

/-- Past a one-edge interval, the walk continues as the next interval. -/

theorem m1_left_ext_bounds_gen {rL : Fin (numIntervals C)} {n : ℕ} {A : ℝ} {U : Finset Plane}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : IsM1Edge C r)
    (htri : isTriEdge M.X C (C.poly.prev (deg3Idx C r)))
    (hdm : m1Delta C r ≤ Real.pi / 3) (hR : RExtAt C rL n A U)
    (h2 : 2 ≤ (cornerUpperL_gen C rL n).card) (hdisj : Disjoint U (cornerUpperL_gen C rL n)) :
    Real.arccos (5 / 6) ≤ m1Delta C r + (A + intConc C rL (n + 1)) ∧
    (m1AlphaOut C r ≤ 7 * Real.pi / 12 →
      7 * Real.pi / 30 ≤ m1Delta C r + (A + intConc C rL (n + 1))) := by
  obtain ⟨hlenL, hB, hA0, hUX, s, hs, a₀, hsr, ha₀_lo, ha₀_hi⟩ := hR
  have hpi := Real.pi_pos
  have hdm0 := h.m1Delta_nonneg
  obtain ⟨t, ht, a₁, htr, ha₁_lo, ha₁_hi, ha₁_n⟩ :=
    cornerUpperL_left_extreme_gen hr h htri hlenL hB hdm h2
  have hst : s ≠ t := fun hEq => Finset.disjoint_left.mp hdisj hs (hEq ▸ ht)
  have hτ1 := cleanAt_conc_nonneg hB
  have hcM := intConc_eq_walkAngle_sub C rL (n + 1)
  have heL := edge_uVec_eq C (deg3Idx C rL) (n + 1)
  have heR := edge_uVec_eq C (deg3Idx C rL) (n + 2)
  have hθ : walkAngle C (deg3Idx C rL) (n + 2) =
      walkAngle C (deg3Idx C rL) (n + 1) - intConc C rL (n + 1) := by rw [hcM]; ring
  have hd : 1 ≤ dist s t := M.hX (hUX s hs) (cornerUpperL_mem_X_gen ht) hst
  rw [hsr, htr, hθ] at hd
  rw [hθ] at heR
  have hall := outer_free_tri4_arccos heL heR hA0 hτ1 hdm0 ha₀_lo ha₀_hi ha₁_lo ha₁_hi hd
  refine ⟨by linarith, fun h105 => ?_⟩
  have ha₁_n' := ha₁_n (by linarith)
  have hd' := hd
  rw [show walkAngle C (deg3Idx C rL) (n + 1) - intConc C rL (n + 1) + a₁ =
    walkAngle C (deg3Idx C rL) (n + 1) + (a₁ - intConc C rL (n + 1)) by ring] at hd'
  have h420 := outer_m1_q_ext2_ge_420 (b := a₁ - intConc C rL (n + 1)) heL heR hdm0 hτ1 hA0
    ha₀_lo ha₀_hi (by linarith) (by linarith) hd'
  linarith

/-- **Right `M1` free-corner laws for an abstract left flank extreme** (generalizes
`m1_right_free_bounds_gen`): with far slack `B` in place of the second concavity of the right flank
`r' = cycNext r`, `arccos (5/6) ≤ dm1 + (intConc C r' 0 + B)`, and
`7π/30 ≤ dm1 + (intConc C r' 0 + B)` if `bb ≤ 7π/12`. -/

theorem m1_right_ext_bounds_gen {B : ℝ} {V : Finset Plane} (h : IsM1Edge C r)
    (htri : isTriEdge M.X C (deg3Idx C (cycNext (numIntervals_pos C) r)))
    (hdm : m1Delta C r ≤ Real.pi / 3) (hL : LExtAt C (cycNext (numIntervals_pos C) r) B V)
    (h2 : 2 ≤ (cornerUpperR_gen C r).card) (hdisj : Disjoint (cornerUpperR_gen C r) V) :
    Real.arccos (5 / 6) ≤ m1Delta C r + (intConc C (cycNext (numIntervals_pos C) r) 0 + B) ∧
    (m1BetaIn C r ≤ 7 * Real.pi / 12 →
      7 * Real.pi / 30 ≤ m1Delta C r + (intConc C (cycNext (numIntervals_pos C) r) 0 + B)) := by
  obtain ⟨hA', hB0, hVX, t, ht, a₁, htr', ha₁_lo, ha₁_hi'⟩ := hL
  have hpi := Real.pi_pos
  have hdm0 := h.m1Delta_nonneg
  -- transport the right flank into the frame of the `M1` interval
  have hA : CleanAt C r 1 := (cleanAt_succ_of_len_one h.1 0).mpr hA'
  have hc : intConc C r 1 = intConc C (cycNext (numIntervals_pos C) r) 0 :=
    intConc_succ_of_len_one h.1 0
  have hq : intApex C r 2 = intApex C (cycNext (numIntervals_pos C) r) 1 := by
    show qInt (C.poly.v (intVert C r (1 + 1))) (C.poly.v (intVert C r (2 + 1))) =
      qInt (C.poly.v (intVert C (cycNext (numIntervals_pos C) r) 1))
        (C.poly.v (intVert C (cycNext (numIntervals_pos C) r) (1 + 1)))
    rw [intVert_succ_of_len_one h.1 1, intVert_succ_of_len_one h.1 2]
  have hu : uVec (walkAngle C (deg3Idx C r) 2 + a₁) =
      uVec (walkAngle C (deg3Idx C (cycNext (numIntervals_pos C) r)) 1 + a₁) := by
    have h1 := uVec_walkAngle_add_intLen C r 1 a₁
    rw [h.1] at h1; exact h1
  have htr : t = intApex C r 2 + uVec (walkAngle C (deg3Idx C r) 2 + a₁) := by
    rw [hq, hu]; exact htr'
  rw [← hc] at ha₁_hi' ⊢
  obtain ⟨s, hs, γ₀, hsr, hγ_lo, hγ_hi, hγ_n⟩ := cornerUpperR_right_extreme_gen h htri hA hdm h2
  have hst : s ≠ t := fun hEq => Finset.disjoint_left.mp hdisj hs (hEq ▸ ht)
  have hτ1 := cleanAt_conc_nonneg hA
  have hcM := intConc_eq_walkAngle_sub C r 1
  have heL := edge_uVec_eq C (deg3Idx C r) 1
  have heR := edge_uVec_eq C (deg3Idx C r) 2
  have hθ : walkAngle C (deg3Idx C r) 2 = walkAngle C (deg3Idx C r) 1 - intConc C r 1 := by
    rw [hcM]; ring
  have hd : 1 ≤ dist s t := M.hX (cornerUpperR_mem_X_gen hs) (hVX t ht) hst
  rw [hsr, htr, hθ] at hd
  rw [hθ] at heR
  have hall := outer_free_tri4_arccos heL heR hdm0 hτ1 hB0 hγ_lo hγ_hi ha₁_lo ha₁_hi' hd
  refine ⟨by linarith, fun h105 => ?_⟩
  have hγ_n' := hγ_n (by linarith)
  have h420 := outer_m1_q_ext2_ge_420_mirror heL heR hdm0 hτ1 hB0 hγ_lo (by linarith)
    ha₁_lo ha₁_hi' hd
  linarith

/-- **One-sided `M1` bound package** of side kind `k` with consumed concavity `e`: `0 ≤ e`, the
all-shapes bound `allD` and the `≤ 105°` bound `d105` on `dm1 + e`. -/

theorem m1_left_ext_sideBound_gen {rL : Fin (numIntervals C)} {n : ℕ} {A : ℝ} {U : Finset Plane}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : IsM1Edge C r)
    (htri : isTriEdge M.X C (C.poly.prev (deg3Idx C r)))
    (hdm : m1Delta C r ≤ Real.pi / 3) (hR : RExtAt C rL n A U)
    (h2 : 2 ≤ (cornerUpperL_gen C rL n).card) (hdisj : Disjoint U (cornerUpperL_gen C rL n)) :
    M1SideBound (m1Delta C r) (m1AlphaOut C r) .free (A + intConc C rL (n + 1)) := by
  obtain ⟨h1, h105⟩ := m1_left_ext_bounds_gen hr h htri hdm hR h2 hdisj
  have h335 := arccos_five_sixths_gt_335_ddeg
  have h420 : 7 * Real.pi / 30 = (420 : ℝ) * ddeg := by unfold ddeg; ring
  refine ⟨add_nonneg hR.2.2.1 (cleanAt_conc_nonneg hR.2.1), ?_, fun hb => ?_⟩
  · simp only [M1Side.allD]; push_cast; linarith
  · have := h105 hb
    simp only [M1Side.d105]; push_cast; linarith

/-- An abstract left flank extreme on the right of an `M1` corner has the bound package of a
`free` side. -/

theorem m1_right_ext_sideBound_gen {B : ℝ} {V : Finset Plane} (h : IsM1Edge C r)
    (htri : isTriEdge M.X C (deg3Idx C (cycNext (numIntervals_pos C) r)))
    (hdm : m1Delta C r ≤ Real.pi / 3) (hL : LExtAt C (cycNext (numIntervals_pos C) r) B V)
    (h2 : 2 ≤ (cornerUpperR_gen C r).card) (hdisj : Disjoint (cornerUpperR_gen C r) V) :
    M1SideBound (m1Delta C r) (m1BetaIn C r) .free
      (intConc C (cycNext (numIntervals_pos C) r) 0 + B) := by
  obtain ⟨h1, h105⟩ := m1_right_ext_bounds_gen h htri hdm hL h2 hdisj
  have h335 := arccos_five_sixths_gt_335_ddeg
  have h420 : 7 * Real.pi / 30 = (420 : ℝ) * ddeg := by unfold ddeg; ring
  refine ⟨add_nonneg (cleanAt_conc_nonneg hL.1) hL.2.1, ?_, fun hb => ?_⟩
  · simp only [M1Side.allD]; push_cast; linarith
  · have := h105 hb
    simp only [M1Side.d105]; push_cast; linarith

/-- **`M1_lo` edge credits from bound packages** (`m1_lo_edge_credits` with the side witnesses
replaced by their one-sided bounds). -/

theorem cornerUpperL_three_ge_600_gen {rL : Fin (numIntervals C)} {n : ℕ}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : IsM1Edge C r)
    (htri : isTriEdge M.X C (C.poly.prev (deg3Idx C r)))
    (hlen : intLen C rL = n + 3) (hB : CleanAt C rL (n + 1))
    (hdm : m1Delta C r ≤ Real.pi / 3) (h3 : 3 ≤ (cornerUpperL_gen C rL n).card) :
    (600 : ℝ) * ddeg ≤ m1Delta C r + intConc C rL (n + 1) := by
  have hs := three_unit_neighbors_span (M := M)
    (U := cornerUpperL_gen C rL n) (fun _ hu => cornerUpperL_mem_X_gen hu) h3
    (fun u hu => by
      obtain ⟨a, he, h0, hπ, hlo, hhi, _⟩ := cornerUpperL_gen_sector hr h htri hlen hB hdm u hu
      exact ⟨a, he, h0, hπ, hlo, hhi⟩)
  rw [← pi_div_three_eq_ddeg]
  linarith

/-- The right-corner mirror of `cornerUpperL_three_ge_600_gen`. -/

theorem cornerUpperR_three_ge_600_gen (h : IsM1Edge C r)
    (htri : isTriEdge M.X C (deg3Idx C (cycNext (numIntervals_pos C) r)))
    (hB : CleanAt C r 1) (hdm : m1Delta C r ≤ Real.pi / 3)
    (h3 : 3 ≤ (cornerUpperR_gen C r).card) :
    (600 : ℝ) * ddeg ≤ m1Delta C r + intConc C r 1 := by
  have hs := three_unit_neighbors_span (M := M)
    (U := cornerUpperR_gen C r) (fun _ hu => cornerUpperR_mem_X_gen hu) h3
    (fun u hu => by
      obtain ⟨a, he, h0, hπ, hlo, hhi, _⟩ := cornerUpperR_gen_sector h htri hB hdm u hu
      exact ⟨a, he, h0, hπ, hlo, hhi⟩)
  rw [← pi_div_three_eq_ddeg]
  linarith

/-! ## Unilateral broken/free alternatives -/

private theorem free_bound_of_600 {dm ang e : ℝ} (he : 0 ≤ e)
    (h600 : (600 : ℝ) * ddeg ≤ dm + e) : M1SideBound dm ang .free e := by
  refine ⟨he, ?_, fun _ => ?_⟩ <;>
    simp only [M1Side.allD, M1Side.d105] <;> push_cast <;> linarith [ddeg_pos]

private theorem oneTau_bound_of_900 {dm ang e : ℝ} (he : 0 ≤ e)
    (h900 : (900 : ℝ) * ddeg ≤ dm + e) : M1SideBound dm ang .oneTau e := by
  refine ⟨he, ?_, fun _ => ?_⟩ <;>
    simp only [M1Side.allD, M1Side.d105] <;> push_cast <;> linarith [ddeg_pos]

private theorem two_disjoint {U V : Finset Plane}
    (hn : ¬ (V.card ≤ 1 ∨ (V.card = 2 ∧ ¬ Disjoint U V)))
    (h3 : ¬ 3 ≤ V.card) : 2 ≤ V.card ∧ Disjoint U V := by
  have h2 : V.card = 2 := by omega
  exact ⟨by omega, by by_contra hd; exact hn (Or.inr ⟨h2, hd⟩)⟩

/-- A free left flank is broken or supplies the full M1 side bound. -/

private theorem free_sideBound_of_bounds {dm ang e : ℝ} (he : 0 ≤ e)
    (h : Real.arccos (5 / 6) ≤ dm + e ∧
      (ang ≤ 7 * Real.pi / 12 → 7 * Real.pi / 30 ≤ dm + e)) :
    M1SideBound dm ang .free e := by
  refine ⟨he, ?_, fun ha => ?_⟩
  · have := arccos_five_sixths_gt_335_ddeg
    simp only [M1Side.allD]; push_cast; linarith [h.1]
  · have := h.2 ha
    simp only [M1Side.d105]; push_cast
    unfold ddeg; linarith

private theorem oneTau_sideBound_of_bounds {dm ang e : ℝ} (he : 0 ≤ e)
    (h : Real.pi / 3 ≤ dm + e ∧
      (ang ≤ 7 * Real.pi / 12 → 3 * Real.pi / 8 ≤ dm + e)) :
    M1SideBound dm ang .oneTau e := by
  refine ⟨he, ?_, fun ha => ?_⟩
  · have := h.1
    simp only [M1Side.allD]; push_cast; unfold ddeg; linarith
  · have := h.2 ha
    simp only [M1Side.d105]; push_cast; unfold ddeg; linarith

theorem m1_left_free_dichotomy_gen {rL : Fin (numIntervals C)} {n : ℕ}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : IsM1Edge C r)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hf : RFreeAt C rL n) :
    M1BrokenL_gen C rL n ∨ M1SideBound (m1Delta C r) (m1AlphaOut C r) .free
      (intConc C rL n + intConc C rL (n + 1)) := by
  classical
  have htri : isTriEdge M.X C (C.poly.prev (deg3Idx C r)) := by
    simpa only [hr] using RFreeAt.triLast hf
  by_cases hb : M1BrokenL_gen C rL n
  · exact Or.inl hb
  right
  by_cases h3 : 3 ≤ (cornerUpperL_gen C rL n).card
  · have hs := cornerUpperL_three_ge_600_gen hr h htri hf.1 hf.2.2.1 hdm h3
    have h0 := cleanAt_conc_nonneg hf.2.1
    have h1 := cleanAt_conc_nonneg hf.2.2.1
    exact free_bound_of_600 (by linarith) (by linarith)
  · obtain ⟨h2, hd⟩ := two_disjoint hb h3
    have hb := m1_left_free_bounds_gen hr h htri hf.1 hdm
      ⟨hf.2.1, hf.2.2.1, hf.2.2.2, h2, hd⟩
    exact free_sideBound_of_bounds
      (add_nonneg (cleanAt_conc_nonneg hf.2.1) (cleanAt_conc_nonneg hf.2.2.1))
      ⟨hb.1, fun ha => (hb.2.2 ha).1⟩

theorem m1_left_oneTau_dichotomy_gen {rL : Fin (numIntervals C)} {k : ℕ}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : IsM1Edge C r)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hf : R1TauAt C rL k) :
    M1BrokenL_gen C rL (k + 2) ∨ M1SideBound (m1Delta C r) (m1AlphaOut C r) .oneTau
      (intConc C rL k + intConc C rL (k + 1) +
        intConc C rL (k + 2) + intConc C rL (k + 3)) := by
  classical
  have htri : isTriEdge M.X C (C.poly.prev (deg3Idx C r)) := by
    simpa only [hr] using RFreeAt.triLast hf.2
  by_cases hb : M1BrokenL_gen C rL (k + 2)
  · exact Or.inl hb
  right
  have h0 := cleanAt_conc_nonneg hf.1.1
  have h1 := cleanAt_conc_nonneg hf.1.2.1
  have h2 := cleanAt_conc_nonneg hf.1.2.2.1
  have h3c : 0 ≤ intConc C rL (k + 3) := cleanAt_conc_nonneg hf.2.2.2.1
  by_cases h3 : 3 ≤ (cornerUpperL_gen C rL (k + 2)).card
  · have hs := cornerUpperL_three_ge_600_gen hr h htri hf.2.1 hf.2.2.2.1 hdm h3
    have hh := (freePair_conc_ge hf.1.1 hf.1.2.1 hf.1.2.2.1 hf.1.2.2.2.1
      hf.1.2.2.2.2.1 hf.1.2.2.2.2.2).2
    rw [pi_div_six_eq_ddeg] at hh
    exact oneTau_bound_of_900 (by linarith) (by linarith)
  · obtain ⟨h2u, hd⟩ := two_disjoint hb h3
    have hb := m1_left_oneTau_bounds_gen hr h htri (by have := hf.2.1; omega) hdm
      ⟨hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2, h2u, hd⟩ hf.1
    exact oneTau_sideBound_of_bounds (by linarith) ⟨hb.1, hb.2.1⟩

theorem m1_right_free_dichotomy_gen (h : IsM1Edge C r)
    (hdm : m1Delta C r ≤ Real.pi / 3)
    (hf : LFreeAt C (cycNext (numIntervals_pos C) r)) :
    M1BrokenR_gen C r ∨ M1SideBound (m1Delta C r) (m1BetaIn C r) .free
      (intConc C r 1 + intConc C r 2) := by
  classical
  have htri := LFreeAt.triFirst hf
  by_cases hb : M1BrokenR_gen C r
  · exact Or.inl hb
  right
  have hA : CleanAt C r 1 := (cleanAt_succ_of_len_one h.1 0).mpr hf.1
  have hB : CleanAt C r 2 := (cleanAt_succ_of_len_one h.1 1).mpr hf.2.1
  by_cases h3 : 3 ≤ (cornerUpperR_gen C r).card
  · have hs := cornerUpperR_three_ge_600_gen h htri hA hdm h3
    have h0 := cleanAt_conc_nonneg hA
    have h1 := cleanAt_conc_nonneg hB
    exact free_bound_of_600 (by linarith) (by linarith)
  · have hb' : ¬ ((cornerUpperR_gen C r).card ≤ 1 ∨
        ((cornerUpperR_gen C r).card = 2 ∧
          ¬ Disjoint (apexUpper C r 1) (cornerUpperR_gen C r))) := by
      simpa only [M1BrokenR_gen, disjoint_comm] using hb
    obtain ⟨h2, hd⟩ := two_disjoint hb' h3
    have h2a : 2 ≤ (apexUpper C r 1).card := by
      rw [apexUpper_succ_of_len_one h.1 0]
      exact hf.2.2
    have hb := m1_right_free_bounds_gen h htri hdm ⟨hA, hB, h2, h2a, hd.symm⟩
    exact free_sideBound_of_bounds
      (add_nonneg (cleanAt_conc_nonneg hA) (cleanAt_conc_nonneg hB))
      ⟨hb.1, fun ha => (hb.2.2 ha).1⟩

theorem m1_right_oneTau_dichotomy_gen (h : IsM1Edge C r)
    (hdm : m1Delta C r ≤ Real.pi / 3)
    (hf : L1TauAt C (cycNext (numIntervals_pos C) r)) :
    M1BrokenR_gen C r ∨ M1SideBound (m1Delta C r) (m1BetaIn C r) .oneTau
      (intConc C r 1 + intConc C r 2 + intConc C r 3 + intConc C r 4) := by
  classical
  have htri := LFreeAt.triFirst hf.1
  by_cases hb : M1BrokenR_gen C r
  · exact Or.inl hb
  right
  have hA : CleanAt C r 1 := (cleanAt_succ_of_len_one h.1 0).mpr hf.1.1
  have hP : FreePairAt C r 2 := (freePairAt_succ_of_len_one h.1 1).mpr hf.2
  have h0 := cleanAt_conc_nonneg hA
  have h1 := cleanAt_conc_nonneg hP.1
  have h2 := cleanAt_conc_nonneg hP.2.1
  have h3c := cleanAt_conc_nonneg hP.2.2.1
  by_cases h3 : 3 ≤ (cornerUpperR_gen C r).card
  · have hs := cornerUpperR_three_ge_600_gen h htri hA hdm h3
    have hh := (freePair_conc_ge hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1
      hP.2.2.2.2.1 hP.2.2.2.2.2).2
    rw [pi_div_six_eq_ddeg] at hh
    exact oneTau_bound_of_900 (by linarith) (by linarith)
  · have hb' : ¬ ((cornerUpperR_gen C r).card ≤ 1 ∨
        ((cornerUpperR_gen C r).card = 2 ∧
          ¬ Disjoint (apexUpper C r 1) (cornerUpperR_gen C r))) := by
      simpa only [M1BrokenR_gen, disjoint_comm] using hb
    obtain ⟨h2u, hd⟩ := two_disjoint hb' h3
    have h2a : 2 ≤ (apexUpper C r 1).card := by
      rw [apexUpper_succ_of_len_one h.1 0]
      exact hf.1.2.2
    have hb := m1_right_oneTau_bounds_gen h htri hdm ⟨hA, hP.1, h2u, h2a, hd.symm⟩ hP
    exact oneTau_sideBound_of_bounds (by linarith) ⟨hb.1, hb.2.1⟩

theorem m1_left_lawA_dichotomy_gen {rL : Fin (numIntervals C)} {n : ℕ} {u5 : Plane}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : IsM1Edge C r)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hf : Mid5LawAR C rL n u5) :
    M1BrokenL_gen C rL n ∨ M1SideBound (m1Delta C r) (m1AlphaOut C r) .free
      (mid5GapR C rL (n + 1) u5 + intConc C rL (n + 1)) := by
  classical
  have htri : isTriEdge M.X C (C.poly.prev (deg3Idx C r)) := by
    simpa only [hr] using Mid5LawAR.triLast hf
  by_cases hb : M1BrokenL_gen C rL n
  · exact Or.inl hb
  right
  by_cases h3 : 3 ≤ (cornerUpperL_gen C rL n).card
  · have hs := cornerUpperL_three_ge_600_gen hr h htri hf.hlen hf.hclean hdm h3
    have h0 := hf.corner.gapR_nonneg
    have h1 := cleanAt_conc_nonneg hf.hclean
    exact free_bound_of_600 (by linarith) (by linarith)
  · obtain ⟨h2, hd⟩ := two_disjoint hb h3
    exact m1_left_ext_sideBound_gen hr h htri hdm hf.rExt h2
      (Finset.disjoint_left.mpr fun _ hu hv =>
        Finset.disjoint_left.mp hd (Finset.mem_erase.mp hu).2 hv)

/-- A Law A right flank is broken or supplies the free-side bound. -/

theorem m1_right_lawA_dichotomy_gen {u5 : Plane} (h : IsM1Edge C r)
    (hdm : m1Delta C r ≤ Real.pi / 3)
    (hf : Mid5LawAL C (cycNext (numIntervals_pos C) r) u5) :
    M1BrokenR_gen C r ∨ M1SideBound (m1Delta C r) (m1BetaIn C r) .free
      (intConc C (cycNext (numIntervals_pos C) r) 0 +
        mid5GapL C (cycNext (numIntervals_pos C) r) 2 u5) := by
  classical
  have htri := Mid5LawAL.triFirst hf
  by_cases hb : M1BrokenR_gen C r
  · exact Or.inl hb
  right
  have hA : CleanAt C r 1 := (cleanAt_succ_of_len_one h.1 0).mpr hf.hclean
  by_cases h3 : 3 ≤ (cornerUpperR_gen C r).card
  · have hs := cornerUpperR_three_ge_600_gen h htri hA hdm h3
    rw [intConc_succ_of_len_one h.1 0] at hs
    have h0 := hf.corner.gapL_nonneg
    have h1 := cleanAt_conc_nonneg hf.hclean
    exact free_bound_of_600 (by linarith) (by linarith)
  · have hb' : ¬ ((cornerUpperR_gen C r).card ≤ 1 ∨
        ((cornerUpperR_gen C r).card = 2 ∧
          ¬ Disjoint (apexUpper C r 1) (cornerUpperR_gen C r))) := by
      simpa only [M1BrokenR_gen, disjoint_comm] using hb
    obtain ⟨h2, hd⟩ := two_disjoint hb' h3
    rw [apexUpper_succ_of_len_one h.1 0] at hd
    exact m1_right_ext_sideBound_gen h htri hdm hf.lExt h2
      (Finset.disjoint_left.mpr fun _ hu hv =>
        Finset.disjoint_left.mp hd (Finset.mem_erase.mp hv).2 hu)

private theorem broken_exists_reservation {U V : Finset Plane}
    (h : V.card ≤ 1 ∨ (V.card = 2 ∧ ¬ Disjoint U V)) :
    ∃ sOpt : Option Plane,
      (∀ s, sOpt = some s → s ∈ U ∩ V) ∧
      (V \ (match sOpt with | none => ∅ | some s => {s})).card ≤ 1 := by
  classical
  rcases h with h1 | ⟨h2, hd⟩
  · exact ⟨none, by simp, by simpa using h1⟩
  · obtain ⟨s, hsU, hsV⟩ := Finset.not_disjoint_iff.mp hd
    refine ⟨some s, ?_, ?_⟩
    · intro t ht
      have : s = t := Option.some.inj ht
      subst t
      exact Finset.mem_inter.mpr ⟨hsU, hsV⟩
    · change (V \ {s}).card ≤ 1
      rw [Finset.sdiff_singleton_eq_erase]
      have hc := Finset.card_erase_add_one hsV
      omega

/-- A broken left corner leaves at most one upper neighbor after reserving
at most one shared neighbor. -/

theorem m1BrokenL_ext_le_one_gen {rL : Fin (numIntervals C)} {n : ℕ}
    (h : M1BrokenL_gen C rL n) :
    ∃ sOpt : Option Plane,
      (∀ s, sOpt = some s → s ∈ apexUpper C rL n ∩ cornerUpperL_gen C rL n) ∧
      (cornerUpperL_gen C rL n \ (match sOpt with | none => ∅ | some s => {s})).card ≤ 1 :=
  broken_exists_reservation h

/-- The mirror reservation at a broken right corner. -/

theorem m1BrokenR_ext_le_one_gen (h : M1BrokenR_gen C r) :
    ∃ sOpt : Option Plane,
      (∀ s, sOpt = some s → s ∈ cornerUpperR_gen C r ∩ apexUpper C r 1) ∧
      (cornerUpperR_gen C r \ (match sOpt with | none => ∅ | some s => {s})).card ≤ 1 := by
  have h' : (cornerUpperR_gen C r).card ≤ 1 ∨
      ((cornerUpperR_gen C r).card = 2 ∧
        ¬ Disjoint (apexUpper C r 1) (cornerUpperR_gen C r)) := by
    simpa only [M1BrokenR_gen, disjoint_comm] using h
  obtain ⟨s, hs, hc⟩ := broken_exists_reservation h'
  exact ⟨s, fun t ht => by simpa only [Finset.inter_comm] using hs t ht, hc⟩

theorem m1_left_ext_phase_gen {rL : Fin (numIntervals C)} {n : ℕ} {A : ℝ} {U : Finset Plane}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : IsM1Edge C r)
    (htri : isTriEdge M.X C (C.poly.prev (deg3Idx C r)))
    (hdm : m1Delta C r ≤ Real.pi / 3) (hR : RExtAt C rL n A U)
    (h2 : 2 ≤ (cornerUpperL_gen C rL n).card) (hdisj : Disjoint U (cornerUpperL_gen C rL n)) :
    Real.arccos (5 / 6) ≤ m1Delta C r + (A + intConc C rL (n + 1)) ∧
    Real.pi / 3 ≤ m1Delta C r + 2 * intConc C rL (n + 1) + A ∧
    (m1AlphaOut C r ≤ 7 * Real.pi / 12 →
      7 * Real.pi / 30 ≤ m1Delta C r + (A + intConc C rL (n + 1)) ∧
      5 * Real.pi / 12 ≤ m1Delta C r + 2 * intConc C rL (n + 1) + A) := by
  obtain ⟨hlenL, hB, hA0, hUX, s, hs, a₀, hsr, ha₀_lo, ha₀_hi⟩ := hR
  have hpi := Real.pi_pos
  have hdm0 := h.m1Delta_nonneg
  obtain ⟨t, ht, a₁, htr, ha₁_lo, ha₁_hi, ha₁_n⟩ :=
    cornerUpperL_left_extreme_gen hr h htri hlenL hB hdm h2
  have hst : s ≠ t := fun hEq => Finset.disjoint_left.mp hdisj hs (hEq ▸ ht)
  have hτ1 := cleanAt_conc_nonneg hB
  have hcM := intConc_eq_walkAngle_sub C rL (n + 1)
  have heL := edge_uVec_eq C (deg3Idx C rL) (n + 1)
  have heR := edge_uVec_eq C (deg3Idx C rL) (n + 2)
  have hθ : walkAngle C (deg3Idx C rL) (n + 2) =
      walkAngle C (deg3Idx C rL) (n + 1) - intConc C rL (n + 1) := by rw [hcM]; ring
  have hd : 1 ≤ dist s t := M.hX (hUX s hs) (cornerUpperL_mem_X_gen ht) hst
  rw [hsr, htr, hθ] at hd
  rw [hθ] at heR
  have hall := outer_free_tri4_arccos heL heR hA0 hτ1 hdm0 ha₀_lo ha₀_hi ha₁_lo ha₁_hi hd
  have hps := outer_phase_shift_unmerged heL heR hτ1
    (intConc_le_two_pi_div_three C rL (n + 1)) ha₀_lo ha₁_hi hd
  refine ⟨by linarith, by linarith, fun h105 => ?_⟩
  have ha₁_n' := ha₁_n (by linarith)
  have hd' := hd
  rw [show walkAngle C (deg3Idx C rL) (n + 1) - intConc C rL (n + 1) + a₁ =
    walkAngle C (deg3Idx C rL) (n + 1) + (a₁ - intConc C rL (n + 1)) by ring] at hd'
  have h420 := outer_m1_q_ext2_ge_420 (b := a₁ - intConc C rL (n + 1)) heL heR hdm0 hτ1 hA0
    ha₀_lo ha₀_hi (by linarith) (by linarith) hd'
  exact ⟨by linarith, by linarith⟩

theorem m1_right_ext_phase_gen {B : ℝ} {V : Finset Plane} (h : IsM1Edge C r)
    (htri : isTriEdge M.X C (deg3Idx C (cycNext (numIntervals_pos C) r)))
    (hdm : m1Delta C r ≤ Real.pi / 3) (hL : LExtAt C (cycNext (numIntervals_pos C) r) B V)
    (h2 : 2 ≤ (cornerUpperR_gen C r).card) (hdisj : Disjoint (cornerUpperR_gen C r) V) :
    Real.arccos (5 / 6) ≤ m1Delta C r + (intConc C (cycNext (numIntervals_pos C) r) 0 + B) ∧
    Real.pi / 3 ≤ m1Delta C r + 2 * intConc C (cycNext (numIntervals_pos C) r) 0 + B ∧
    (m1BetaIn C r ≤ 7 * Real.pi / 12 →
      7 * Real.pi / 30 ≤ m1Delta C r + (intConc C (cycNext (numIntervals_pos C) r) 0 + B) ∧
      5 * Real.pi / 12 ≤ m1Delta C r + 2 * intConc C (cycNext (numIntervals_pos C) r) 0 + B) := by
  obtain ⟨hA', hB0, hVX, t, ht, a₁, htr', ha₁_lo, ha₁_hi'⟩ := hL
  have hpi := Real.pi_pos
  have hdm0 := h.m1Delta_nonneg
  -- transport the right flank into the frame of the `M1` interval
  have hA : CleanAt C r 1 := (cleanAt_succ_of_len_one h.1 0).mpr hA'
  have hc : intConc C r 1 = intConc C (cycNext (numIntervals_pos C) r) 0 :=
    intConc_succ_of_len_one h.1 0
  have hq : intApex C r 2 = intApex C (cycNext (numIntervals_pos C) r) 1 := by
    show qInt (C.poly.v (intVert C r (1 + 1))) (C.poly.v (intVert C r (2 + 1))) =
      qInt (C.poly.v (intVert C (cycNext (numIntervals_pos C) r) 1))
        (C.poly.v (intVert C (cycNext (numIntervals_pos C) r) (1 + 1)))
    rw [intVert_succ_of_len_one h.1 1, intVert_succ_of_len_one h.1 2]
  have hu : uVec (walkAngle C (deg3Idx C r) 2 + a₁) =
      uVec (walkAngle C (deg3Idx C (cycNext (numIntervals_pos C) r)) 1 + a₁) := by
    have h1 := uVec_walkAngle_add_intLen C r 1 a₁
    rw [h.1] at h1; exact h1
  have htr : t = intApex C r 2 + uVec (walkAngle C (deg3Idx C r) 2 + a₁) := by
    rw [hq, hu]; exact htr'
  rw [← hc] at ha₁_hi' ⊢
  obtain ⟨s, hs, γ₀, hsr, hγ_lo, hγ_hi, hγ_n⟩ := cornerUpperR_right_extreme_gen h htri hA hdm h2
  have hst : s ≠ t := fun hEq => Finset.disjoint_left.mp hdisj hs (hEq ▸ ht)
  have hτ1 := cleanAt_conc_nonneg hA
  have hcM := intConc_eq_walkAngle_sub C r 1
  have heL := edge_uVec_eq C (deg3Idx C r) 1
  have heR := edge_uVec_eq C (deg3Idx C r) 2
  have hθ : walkAngle C (deg3Idx C r) 2 = walkAngle C (deg3Idx C r) 1 - intConc C r 1 := by
    rw [hcM]; ring
  have hd : 1 ≤ dist s t := M.hX (cornerUpperR_mem_X_gen hs) (hVX t ht) hst
  rw [hsr, htr, hθ] at hd
  rw [hθ] at heR
  have hall := outer_free_tri4_arccos heL heR hdm0 hτ1 hB0 hγ_lo hγ_hi ha₁_lo ha₁_hi' hd
  have hps := outer_phase_shift_unmerged heL heR hτ1
    (intConc_le_two_pi_div_three C r 1) hγ_lo ha₁_hi' hd
  refine ⟨by linarith, by linarith, fun h105 => ?_⟩
  have hγ_n' := hγ_n (by linarith)
  have h420 := outer_m1_q_ext2_ge_420_mirror heL heR hdm0 hτ1 hB0 hγ_lo (by linarith)
    ha₁_lo ha₁_hi' hd
  exact ⟨by linarith, by linarith⟩

/-! ## Flank-set reservation interfaces

These alternatives use the actual selectable set carried by the neighboring class,
so the reserved witness belongs to that class even for an erased Law A set.
-/

def M1BrokenAt (U V : Finset Plane) : Prop :=
  V.card ≤ 1 ∨ (V.card = 2 ∧ ¬ Disjoint U V)

theorem m1BrokenAt_ext_le_one {U V : Finset Plane} (h : M1BrokenAt U V) :
    ∃ sOpt : Option Plane,
      (∀ s, sOpt = some s → s ∈ U ∩ V) ∧
      (V \ (match sOpt with | none => ∅ | some s => {s})).card ≤ 1 :=
  broken_exists_reservation h

/-- The actual selectable set is the only set used in the abstract left alternative. -/
theorem m1_left_ext_dichotomy_gen {rL : Fin (numIntervals C)} {n : ℕ}
    {A : ℝ} {U : Finset Plane} (hr : cycNext (numIntervals_pos C) rL = r)
    (h : IsM1Edge C r) (hdm : m1Delta C r ≤ Real.pi / 3)
    (hf : RExtAt C rL n A U) :
    M1BrokenAt U (cornerUpperL_gen C rL n) ∨
    M1SideBound (m1Delta C r) (m1AlphaOut C r) .free (A + intConc C rL (n + 1)) := by
  classical
  have htri : isTriEdge M.X C (C.poly.prev (deg3Idx C r)) := by
    have he : intVert C rL (n + 3) = deg3Idx C r := by
      rw [← hf.1, intVert_last, hr]
    rw [← he, intVert_prev_succ]
    exact hf.2.1.2.1
  by_cases hb : M1BrokenAt U (cornerUpperL_gen C rL n)
  · exact Or.inl hb
  right
  by_cases h3 : 3 ≤ (cornerUpperL_gen C rL n).card
  · have hc := cornerUpperL_three_ge_600_gen hr h htri hf.1 hf.2.1 hdm h3
    exact free_bound_of_600 (add_nonneg hf.2.2.1 (cleanAt_conc_nonneg hf.2.1))
      (by linarith [hf.2.2.1])
  · obtain ⟨h2, hd⟩ := two_disjoint hb h3
    exact m1_left_ext_sideBound_gen hr h htri hdm hf h2 hd

/-- The mirrored alternative carries the right class's actual selectable set. -/
theorem m1_right_ext_dichotomy_gen {B : ℝ} {V : Finset Plane}
    (h : IsM1Edge C r) (hdm : m1Delta C r ≤ Real.pi / 3)
    (hf : LExtAt C (cycNext (numIntervals_pos C) r) B V) :
    M1BrokenAt V (cornerUpperR_gen C r) ∨
    M1SideBound (m1Delta C r) (m1BetaIn C r) .free
      (intConc C (cycNext (numIntervals_pos C) r) 0 + B) := by
  classical
  have htri : isTriEdge M.X C (deg3Idx C (cycNext (numIntervals_pos C) r)) := by
    have ht := hf.1.2.2
    rwa [intVert_zero] at ht
  have hA : CleanAt C r 1 := (cleanAt_succ_of_len_one h.1 0).mpr hf.1
  by_cases hb : M1BrokenAt V (cornerUpperR_gen C r)
  · exact Or.inl hb
  right
  by_cases h3 : 3 ≤ (cornerUpperR_gen C r).card
  · have hc := cornerUpperR_three_ge_600_gen h htri hA hdm h3
    rw [intConc_succ_of_len_one h.1 0] at hc
    exact free_bound_of_600 (add_nonneg (cleanAt_conc_nonneg hf.1) hf.2.1)
      (by linarith [hf.2.1])
  · obtain ⟨h2, hd⟩ := two_disjoint hb h3
    exact m1_right_ext_sideBound_gen h htri hdm hf h2 hd.symm

/-- The abstract left one-tau law uses precisely the weighted inner credit
already present in `RFlankOKV9`. -/
theorem m1_left_tau_ext_dichotomy_gen {rL : Fin (numIntervals C)} {n : ℕ}
    {A inner : ℝ} {U : Finset Plane} (hr : cycNext (numIntervals_pos C) rL = r)
    (h : IsM1Edge C r) (hdm : m1Delta C r ≤ Real.pi / 3)
    (hf : RExtAt C rL n A U) (hi : Real.pi / 6 ≤ inner + A / 2) :
    M1BrokenAt U (cornerUpperL_gen C rL n) ∨
    M1SideBound (m1Delta C r) (m1AlphaOut C r) .oneTau
      (inner + A + intConc C rL (n + 1)) := by
  classical
  have htri : isTriEdge M.X C (C.poly.prev (deg3Idx C r)) := by
    have he : intVert C rL (n + 3) = deg3Idx C r := by
      rw [← hf.1, intVert_last, hr]
    rw [← he, intVert_prev_succ]
    exact hf.2.1.2.1
  have he : 0 ≤ inner + A + intConc C rL (n + 1) := by
    linarith [hf.2.2.1, cleanAt_conc_nonneg hf.2.1, Real.pi_pos]
  by_cases hb : M1BrokenAt U (cornerUpperL_gen C rL n)
  · exact Or.inl hb
  right
  by_cases h3 : 3 ≤ (cornerUpperL_gen C rL n).card
  · have hc := cornerUpperL_three_ge_600_gen hr h htri hf.1 hf.2.1 hdm h3
    rw [pi_div_six_eq_ddeg] at hi
    exact oneTau_bound_of_900 he (by linarith [hf.2.2.1])
  · obtain ⟨h2, hd⟩ := two_disjoint hb h3
    obtain ⟨_, hp, hp105⟩ := m1_left_ext_phase_gen hr h htri hdm hf h2 hd
    apply oneTau_sideBound_of_bounds he
    exact ⟨by linarith [h.m1Delta_nonneg], fun ha => by
      have := (hp105 ha).2
      linarith [h.m1Delta_nonneg]⟩

/-- The right abstract one-tau law needs only the right triangular flank. -/
theorem m1_right_tau_ext_dichotomy_gen {B inner : ℝ} {V : Finset Plane}
    (h : IsM1Edge C r) (hdm : m1Delta C r ≤ Real.pi / 3)
    (hf : LExtAt C (cycNext (numIntervals_pos C) r) B V)
    (hi : Real.pi / 6 ≤ B / 2 + inner) :
    M1BrokenAt V (cornerUpperR_gen C r) ∨
    M1SideBound (m1Delta C r) (m1BetaIn C r) .oneTau
      (intConc C (cycNext (numIntervals_pos C) r) 0 + B + inner) := by
  classical
  have htri : isTriEdge M.X C (deg3Idx C (cycNext (numIntervals_pos C) r)) := by
    have ht := hf.1.2.2
    rwa [intVert_zero] at ht
  have hA : CleanAt C r 1 := (cleanAt_succ_of_len_one h.1 0).mpr hf.1
  have he : 0 ≤ intConc C (cycNext (numIntervals_pos C) r) 0 + B + inner := by
    linarith [hf.2.1, cleanAt_conc_nonneg hf.1, Real.pi_pos]
  by_cases hb : M1BrokenAt V (cornerUpperR_gen C r)
  · exact Or.inl hb
  right
  by_cases h3 : 3 ≤ (cornerUpperR_gen C r).card
  · have hc := cornerUpperR_three_ge_600_gen h htri hA hdm h3
    rw [intConc_succ_of_len_one h.1 0] at hc
    rw [pi_div_six_eq_ddeg] at hi
    exact oneTau_bound_of_900 he (by linarith [hf.2.1])
  · obtain ⟨h2, hd⟩ := two_disjoint hb h3
    obtain ⟨_, hp, hp105⟩ := m1_right_ext_phase_gen h htri hdm hf h2 hd.symm
    apply oneTau_sideBound_of_bounds he
    exact ⟨by linarith [h.m1Delta_nonneg], fun ha => by
      have := (hp105 ha).2
      linarith [h.m1Delta_nonneg]⟩

/-- The angle split is purely algebraic and needs no triangular flank. -/
theorem m1_angle_dichotomy_gen (hdm : m1Delta C r ≤ Real.pi / 6) :
    m1AlphaOut C r ≤ 7 * Real.pi / 12 ∨ m1BetaIn C r ≤ 7 * Real.pi / 12 :=
  m1_angle_dichotomy (by have := m1AlphaOut_add_m1BetaIn C r; linarith)

theorem m1_lo_cap_credits_gen (h : IsM1Edge C r)
    (hdm : m1Delta C r ≤ (170 : ℝ) * ddeg)
    {ρL ρR : ℤ} (hρL : ρL ≤ 336) (hρR : ρR ≤ 336)
    {kL kR : M1Side} {eL eR : ℝ}
    (hL : M1SideBound (m1Delta C r) (m1AlphaOut C r) kL eL)
    (hR : M1SideBound (m1Delta C r) (m1BetaIn C r) kR eR) :
    ∃ slL slR : ℝ, 0 ≤ slL ∧ 0 ≤ slR ∧
      intervalTurn C r + slL + slR ≤ ((0 : ℤ) : ℝ) * ddeg ∧
      ((kL.creditLo + OuterMntiPentagon.reserveAt ρL kL : ℤ) : ℝ) * ddeg ≤ eL + slL ∧
      ((kR.creditLo + OuterMntiPentagon.reserveAt ρR kR : ℤ) : ℝ) * ddeg ≤ slR + eR := by
  have hdd := ddeg_pos
  have hdm6 : m1Delta C r ≤ Real.pi / 6 := by rw [pi_div_six_eq_ddeg]; linarith
  obtain ⟨hL0, hLa, hL5⟩ := hL
  obtain ⟨hR0, hRa, hR5⟩ := hR
  obtain ⟨slL, slR, h1, h2, h3, h4, h5⟩ := m1_split_core (cM := 0) (dmax := 170)
    (cL := kL.creditLo + OuterMntiPentagon.reserveAt ρL kL) (cR := kR.creditLo + OuterMntiPentagon.reserveAt ρR kR)
    (by push_cast; linarith [h.m1Delta_nonneg]) (by push_cast; linarith) hL0 hR0 hLa hRa
    ((m1_angle_dichotomy_gen hdm6).imp hL5 hR5)
    (by cases kL <;> simp [M1Side.creditLo, OuterMntiPentagon.reserveAt, M1Side.allD]; omega)
    (by cases kR <;> simp [M1Side.creditLo, OuterMntiPentagon.reserveAt, M1Side.allD]; omega)
    (by cases kL <;> cases kR <;>
      simp [M1Side.creditLo, OuterMntiPentagon.reserveAt, M1Side.allD, M1Side.d105] <;> omega)
  refine ⟨slL, slR, h1, h2, ?_, h4, h5⟩
  rw [intervalTurn_eq_neg_m1Delta h.1]
  push_cast at h3 ⊢
  linarith

theorem m1_hi_cap_credits_gen (h : IsM1Edge C r)
    (hdm_lo : (170 : ℝ) * ddeg ≤ m1Delta C r)
    (hdm_hi : m1Delta C r ≤ (300 : ℝ) * ddeg)
    {ρL ρR : ℤ} (hρL : ρL ≤ 336) (hρR : ρR ≤ 336)
    {kL kR : M1Side} {eL eR : ℝ}
    (hL : M1SideBound (m1Delta C r) (m1AlphaOut C r) kL eL)
    (hR : M1SideBound (m1Delta C r) (m1BetaIn C r) kR eR) :
    ∃ slL slR : ℝ, 0 ≤ slL ∧ 0 ≤ slR ∧
      intervalTurn C r + slL + slR ≤ ((-170 : ℤ) : ℝ) * ddeg ∧
      ((kL.creditHi + OuterMntiPentagon.reserveAt ρL kL : ℤ) : ℝ) * ddeg ≤ eL + slL ∧
      ((kR.creditHi + OuterMntiPentagon.reserveAt ρR kR : ℤ) : ℝ) * ddeg ≤ slR + eR := by
  have hdd := ddeg_pos
  have hdm6 : m1Delta C r ≤ Real.pi / 6 := by rw [pi_div_six_eq_ddeg]; linarith
  obtain ⟨hL0, hLa, hL5⟩ := hL
  obtain ⟨hR0, hRa, hR5⟩ := hR
  obtain ⟨slL, slR, h1, h2, h3, h4, h5⟩ := m1_split_core (cM := 170) (dmax := 300)
    (cL := kL.creditHi + OuterMntiPentagon.reserveAt ρL kL) (cR := kR.creditHi + OuterMntiPentagon.reserveAt ρR kR)
    (by push_cast; linarith) (by push_cast; linarith) hL0 hR0 hLa hRa
    ((m1_angle_dichotomy_gen hdm6).imp hL5 hR5)
    (by cases kL <;> simp [M1Side.creditHi, OuterMntiPentagon.reserveAt, M1Side.allD]; omega)
    (by cases kR <;> simp [M1Side.creditHi, OuterMntiPentagon.reserveAt, M1Side.allD]; omega)
    (by cases kL <;> cases kR <;>
      simp [M1Side.creditHi, OuterMntiPentagon.reserveAt, M1Side.allD, M1Side.d105] <;> omega)
  refine ⟨slL, slR, h1, h2, ?_, h4, h5⟩
  rw [intervalTurn_eq_neg_m1Delta h.1]
  push_cast at h3 ⊢
  linarith

/-- A neighbor-side allocation retains its actual broken witness. The Boolean is the
`ClassV9` convention: true means the side supplies the unbroken edge cost. -/
structure M1SideAllocation (dm ang : ℝ) (t : FlankTagV9) (sl : ℝ) (Broken : Prop) where
  kind : M1Side
  energy : ℝ
  unbroken : Bool
  bound : M1SideBound dm ang kind energy
  active : unbroken = true → sideOf t = kind ∧ reserveOf t ≤ 336 ∧
    energy - (reserveOf t : ℝ) * ddeg ≤ sl
  broken : unbroken = false → Broken

theorem m1_none_side_bound {dm ang : ℝ} (hd : 0 ≤ dm) :
    M1SideBound dm ang .none 0 := by
  simp [M1SideBound, M1Side.allD, M1Side.d105, hd]

/-- A dichotomy is resolved by testing brokenness, rather than choosing an arbitrary
branch when both the broken predicate and the numerical bound happen to hold. -/
theorem m1_allocate_dichotomy {dm ang sl e : ℝ} {t : FlankTagV9} {k : M1Side}
    {Broken : Prop} (hd : 0 ≤ dm) (hk : sideOf t = k) (hρ : reserveOf t ≤ 336)
    (hs : e - (reserveOf t : ℝ) * ddeg ≤ sl)
    (h : Broken ∨ M1SideBound dm ang k e) :
    ∃ a : M1SideAllocation dm ang t sl Broken, a.unbroken = false ↔ Broken := by
  classical
  by_cases hb : Broken
  · exact ⟨⟨.none, 0, false, m1_none_side_bound hd, by simp,
      fun _ => hb⟩, by simp [hb]⟩
  · exact ⟨⟨k, e, true, h.resolve_left hb, fun _ => ⟨hk, hρ, hs⟩,
      by simp⟩, by simp [hb]⟩

/-- Inactive neighboring tags have zero reserve and need no broken-side selection. -/
theorem m1_allocate_inactive {dm ang sl : ℝ} {t : FlankTagV9} {Broken : Prop}
    (hd : 0 ≤ dm) (hs : 0 ≤ sl) (hk : sideOf t = .none) :
    ∃ a : M1SideAllocation dm ang t sl Broken, a.unbroken = true := by
  have hρ : reserveOf t = 0 := by cases t <;> simp_all [sideOf, reserveOf]
  exact ⟨⟨.none, 0, true, m1_none_side_bound hd,
    fun _ => ⟨hk, by rw [hρ]; norm_num, by simpa [hρ] using hs⟩, by simp⟩, rfl⟩

theorem m1_allocate_left_free {rL : Fin (numIntervals C)} {n : ℕ} {sl : ℝ}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : IsM1Edge C r)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hf : RFreeAt C rL n)
    (hs : intConc C rL n + intConc C rL (n + 1) ≤ sl) :
    ∃ a : M1SideAllocation (m1Delta C r) (m1AlphaOut C r) .plain sl
      (M1BrokenL_gen C rL n), a.unbroken = false ↔ M1BrokenL_gen C rL n :=
  m1_allocate_dichotomy h.m1Delta_nonneg rfl (by norm_num [reserveOf])
    (by simpa [reserveOf] using hs) (m1_left_free_dichotomy_gen hr h hdm hf)

theorem m1_allocate_left_oneTau {rL : Fin (numIntervals C)} {k : ℕ} {sl : ℝ} {ρ : ℤ}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : IsM1Edge C r)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hf : R1TauAt C rL k) (hρ : ρ ≤ 336)
    (hs : intConc C rL k + intConc C rL (k + 1) + intConc C rL (k + 2) +
      intConc C rL (k + 3) - (ρ : ℝ) * ddeg ≤ sl) :
    ∃ a : M1SideAllocation (m1Delta C r) (m1AlphaOut C r) (.oneTau ρ) sl
      (M1BrokenL_gen C rL (k + 2)), a.unbroken = false ↔ M1BrokenL_gen C rL (k + 2) :=
  m1_allocate_dichotomy h.m1Delta_nonneg rfl hρ hs (m1_left_oneTau_dichotomy_gen hr h hdm hf)

theorem m1_allocate_left_lawA {rL : Fin (numIntervals C)} {n : ℕ} {u5 : Plane} {sl : ℝ}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : IsM1Edge C r)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hf : Mid5LawAR C rL n u5)
    (hs : mid5GapR C rL (n + 1) u5 + intConc C rL (n + 1) ≤ sl) :
    ∃ a : M1SideAllocation (m1Delta C r) (m1AlphaOut C r) .plain sl
      (M1BrokenL_gen C rL n), a.unbroken = false ↔ M1BrokenL_gen C rL n :=
  m1_allocate_dichotomy h.m1Delta_nonneg rfl (by norm_num [reserveOf])
    (by simpa [reserveOf] using hs) (m1_left_lawA_dichotomy_gen hr h hdm hf)

theorem m1_allocate_right_free {sl : ℝ} (h : IsM1Edge C r)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hf : LFreeAt C (cycNext (numIntervals_pos C) r))
    (hs : intConc C (cycNext (numIntervals_pos C) r) 0 +
      intConc C (cycNext (numIntervals_pos C) r) 1 ≤ sl) :
    ∃ a : M1SideAllocation (m1Delta C r) (m1BetaIn C r) .plain sl
      (M1BrokenR_gen C r), a.unbroken = false ↔ M1BrokenR_gen C r := by
  have hs' : intConc C r 1 + intConc C r 2 ≤ sl := by
    simpa only [intConc_succ_of_len_one h.1] using hs
  exact m1_allocate_dichotomy h.m1Delta_nonneg rfl (by norm_num [reserveOf])
    (by simpa [reserveOf] using hs') (m1_right_free_dichotomy_gen h hdm hf)

theorem m1_allocate_right_oneTau {sl : ℝ} {ρ : ℤ} (h : IsM1Edge C r)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hf : L1TauAt C (cycNext (numIntervals_pos C) r))
    (hρ : ρ ≤ 336)
    (hs : intConc C (cycNext (numIntervals_pos C) r) 0 +
      intConc C (cycNext (numIntervals_pos C) r) 1 +
      intConc C (cycNext (numIntervals_pos C) r) 2 +
      intConc C (cycNext (numIntervals_pos C) r) 3 - (ρ : ℝ) * ddeg ≤ sl) :
    ∃ a : M1SideAllocation (m1Delta C r) (m1BetaIn C r) (.oneTau ρ) sl
      (M1BrokenR_gen C r), a.unbroken = false ↔ M1BrokenR_gen C r := by
  have hs' : intConc C r 1 + intConc C r 2 + intConc C r 3 + intConc C r 4 -
      (ρ : ℝ) * ddeg ≤ sl := by
    simpa only [intConc_succ_of_len_one h.1] using hs
  exact m1_allocate_dichotomy h.m1Delta_nonneg rfl hρ hs'
    (m1_right_oneTau_dichotomy_gen h hdm hf)

theorem m1_allocate_right_lawA {u5 : Plane} {sl : ℝ} (h : IsM1Edge C r)
    (hdm : m1Delta C r ≤ Real.pi / 3)
    (hf : Mid5LawAL C (cycNext (numIntervals_pos C) r) u5)
    (hs : intConc C (cycNext (numIntervals_pos C) r) 0 +
      mid5GapL C (cycNext (numIntervals_pos C) r) 2 u5 ≤ sl) :
    ∃ a : M1SideAllocation (m1Delta C r) (m1BetaIn C r) .plain sl
      (M1BrokenR_gen C r), a.unbroken = false ↔ M1BrokenR_gen C r :=
  m1_allocate_dichotomy h.m1Delta_nonneg rfl (by norm_num [reserveOf])
    (by simpa [reserveOf] using hs) (m1_right_lawA_dichotomy_gen h hdm hf)

/-- Every realized neighboring right flank supplies either its M1 credit or a
reservation witness in its own selectable set. -/
theorem m1_allocate_left_of_flank {rL : Fin (numIntervals C)}
    {t : FlankTagV9} {sl : ℝ} {U : Finset Plane}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : IsM1Edge C r)
    (hdm : m1Delta C r ≤ Real.pi / 3) (hsl : 0 ≤ sl)
    (hρ : reserveOf t ≤ 336) (hf : RFlankOKV9 C rL t sl U) :
    Nonempty (M1SideAllocation (m1Delta C r) (m1AlphaOut C r) t sl
      (M1BrokenAt U (cornerUpperL_gen C rL (intLen C rL - 3)))) := by
  cases t with
  | none =>
    obtain ⟨a, _⟩ := m1_allocate_inactive (t := .none) (Broken := M1BrokenAt U
      (cornerUpperL_gen C rL (intLen C rL - 3))) h.m1Delta_nonneg hsl rfl
    exact ⟨a⟩
  | plain =>
    obtain ⟨n, A, hR, hs⟩ := hf
    have hn : n = intLen C rL - 3 := by have := hR.1; omega
    obtain ⟨a, _⟩ := m1_allocate_dichotomy h.m1Delta_nonneg (t := .plain) rfl hρ
      (by simpa only [reserveOf, Int.cast_zero, zero_mul, sub_zero] using hs)
      (m1_left_ext_dichotomy_gen hr h hdm hR)
    exact ⟨hn ▸ a⟩
  | oneTau ρ =>
    obtain ⟨n, A, inner, hR, hi, hs⟩ := hf
    have hn : n = intLen C rL - 3 := by have := hR.1; omega
    obtain ⟨a, _⟩ := m1_allocate_dichotomy h.m1Delta_nonneg (t := .oneTau ρ) rfl hρ hs
      (m1_left_tau_ext_dichotomy_gen hr h hdm hR hi)
    exact ⟨hn ▸ a⟩
  | twoTau ρ =>
    obtain ⟨a, _⟩ := m1_allocate_inactive (t := .twoTau ρ) (Broken := M1BrokenAt U
      (cornerUpperL_gen C rL (intLen C rL - 3))) h.m1Delta_nonneg hsl rfl
    exact ⟨a⟩
  | m1 b τ =>
    obtain ⟨a, _⟩ := m1_allocate_inactive (t := .m1 b τ) (Broken := M1BrokenAt U
      (cornerUpperL_gen C rL (intLen C rL - 3))) h.m1Delta_nonneg hsl rfl
    exact ⟨a⟩

/-- The right allocation also follows directly from the abstract class flank. -/
theorem m1_allocate_right_of_flank {t : FlankTagV9} {sl : ℝ} {V : Finset Plane}
    (h : IsM1Edge C r) (hdm : m1Delta C r ≤ Real.pi / 3) (hsl : 0 ≤ sl)
    (hρ : reserveOf t ≤ 336) (hf : LFlankOKV9 C (cycNext (numIntervals_pos C) r) t sl V) :
    Nonempty (M1SideAllocation (m1Delta C r) (m1BetaIn C r) t sl
      (M1BrokenAt V (cornerUpperR_gen C r))) := by
  cases t with
  | none =>
    obtain ⟨a, _⟩ := m1_allocate_inactive (t := .none) (Broken := M1BrokenAt V (cornerUpperR_gen C r))
      h.m1Delta_nonneg hsl rfl
    exact ⟨a⟩
  | plain =>
    obtain ⟨B, hL, hs⟩ := hf
    obtain ⟨a, _⟩ := m1_allocate_dichotomy h.m1Delta_nonneg (t := .plain) rfl hρ
      (by simpa only [reserveOf, Int.cast_zero, zero_mul, sub_zero] using hs)
      (m1_right_ext_dichotomy_gen h hdm hL)
    exact ⟨a⟩
  | oneTau ρ =>
    obtain ⟨B, inner, hL, hi, hs⟩ := hf
    obtain ⟨a, _⟩ := m1_allocate_dichotomy h.m1Delta_nonneg (t := .oneTau ρ) rfl hρ hs
      (m1_right_tau_ext_dichotomy_gen h hdm hL hi)
    exact ⟨a⟩
  | twoTau ρ =>
    obtain ⟨a, _⟩ := m1_allocate_inactive (t := .twoTau ρ) (Broken := M1BrokenAt V (cornerUpperR_gen C r))
      h.m1Delta_nonneg hsl rfl
    exact ⟨a⟩
  | m1 b τ =>
    obtain ⟨a, _⟩ := m1_allocate_inactive (t := .m1 b τ) (Broken := M1BrokenAt V (cornerUpperR_gen C r))
      h.m1Delta_nonneg hsl rfl
    exact ⟨a⟩


/-- The reserve-336 cap covers the actual tag reserve on every active low side. -/
theorem M1SideAllocation.rawLo {dm ang sl z : ℝ} {t : FlankTagV9} {B : Prop}
    (a : M1SideAllocation dm ang t sl B) (hu : a.unbroken = true)
    (hz : ((a.kind.creditLo + OuterMntiPentagon.reserveAt 336 a.kind : ℤ) : ℝ) * ddeg ≤
      a.energy + z) :
    -((FlankTagV9.m1Cost t FlankTagV9.m1Lo : ℤ) : ℝ) * ddeg ≤ sl + z := by
  obtain ⟨hk, hρ, hs⟩ := a.active hu
  have hcost : FlankTagV9.m1Cost t FlankTagV9.m1Lo = -(sideOf t).creditLo := by
    cases t <;> rfl
  have hcap : (sideOf t).creditLo + reserveOf t ≤
      (sideOf t).creditLo + OuterMntiPentagon.reserveAt 336 (sideOf t) := by
    cases t <;> simp [sideOf, reserveOf, OuterMntiPentagon.reserveAt] at hρ ⊢
    exact hρ
  have hc := mul_le_mul_of_nonneg_right (show
      (((sideOf t).creditLo + reserveOf t : ℤ) : ℝ) ≤
        (((sideOf t).creditLo + OuterMntiPentagon.reserveAt 336 (sideOf t) : ℤ) : ℝ)
      by exact_mod_cast hcap) ddeg_pos.le
  rw [hk] at hc
  rw [hcost, hk]
  push_cast at hc hz ⊢
  linarith

/-- The same deduction for the high-band costs 140 and 60. -/
theorem M1SideAllocation.rawHi {dm ang sl z : ℝ} {t : FlankTagV9} {B : Prop}
    (a : M1SideAllocation dm ang t sl B) (hu : a.unbroken = true)
    (hz : ((a.kind.creditHi + OuterMntiPentagon.reserveAt 336 a.kind : ℤ) : ℝ) * ddeg ≤
      a.energy + z) :
    -((FlankTagV9.m1Cost t FlankTagV9.m1Hi : ℤ) : ℝ) * ddeg ≤ sl + z := by
  obtain ⟨hk, hρ, hs⟩ := a.active hu
  have hcost : FlankTagV9.m1Cost t FlankTagV9.m1Hi = -(sideOf t).creditHi := by
    cases t <;> rfl
  have hcap : (sideOf t).creditHi + reserveOf t ≤
      (sideOf t).creditHi + OuterMntiPentagon.reserveAt 336 (sideOf t) := by
    cases t <;> simp [sideOf, reserveOf, OuterMntiPentagon.reserveAt] at hρ ⊢
    exact hρ
  have hc := mul_le_mul_of_nonneg_right (show
      (((sideOf t).creditHi + reserveOf t : ℤ) : ℝ) ≤
        (((sideOf t).creditHi + OuterMntiPentagon.reserveAt 336 (sideOf t) : ℤ) : ℝ)
      by exact_mod_cast hcap) ddeg_pos.le
  rw [hk] at hc
  rw [hcost, hk]
  push_cast at hc hz ⊢
  linarith

/-- Simultaneous low-band allocation, including both raw edges and the same zone slacks. -/
theorem m1_allocate_low (h : IsM1Edge C r) (hd : m1Delta C r ≤ 170 * ddeg)
    {tL tR : FlankTagV9} {sL sR : ℝ} {BL BR : Prop}
    (aL : M1SideAllocation (m1Delta C r) (m1AlphaOut C r) tL sL BL)
    (aR : M1SideAllocation (m1Delta C r) (m1BetaIn C r) tR sR BR) :
    ∃ slL slR, ZoneCert C r 0 slL slR ∧
      (aL.unbroken = true →
        -((FlankTagV9.m1Cost tL FlankTagV9.m1Lo : ℤ) : ℝ) * ddeg ≤ sL + slL) ∧
      (aR.unbroken = true →
        -((FlankTagV9.m1Cost tR FlankTagV9.m1Lo : ℤ) : ℝ) * ddeg ≤ slR + sR) := by
  obtain ⟨slL, slR, hL0, hR0, hz, hL, hR⟩ :=
    m1_lo_cap_credits_gen h hd (le_refl 336) (le_refl 336) aL.bound aR.bound
  refine ⟨slL, slR, ⟨hL0, hR0, hz⟩, fun hu => aL.rawLo hu hL, ?_⟩
  intro hu
  simpa only [add_comm] using aR.rawLo hu (by simpa only [add_comm] using hR)

/-- Simultaneous high-band allocation with the exact 170 node budget. -/
theorem m1_allocate_high (h : IsM1Edge C r)
    (hlo : 170 * ddeg ≤ m1Delta C r) (hhi : m1Delta C r ≤ 300 * ddeg)
    {tL tR : FlankTagV9} {sL sR : ℝ} {BL BR : Prop}
    (aL : M1SideAllocation (m1Delta C r) (m1AlphaOut C r) tL sL BL)
    (aR : M1SideAllocation (m1Delta C r) (m1BetaIn C r) tR sR BR) :
    ∃ slL slR, ZoneCert C r (-170) slL slR ∧
      (aL.unbroken = true →
        -((FlankTagV9.m1Cost tL FlankTagV9.m1Hi : ℤ) : ℝ) * ddeg ≤ sL + slL) ∧
      (aR.unbroken = true →
        -((FlankTagV9.m1Cost tR FlankTagV9.m1Hi : ℤ) : ℝ) * ddeg ≤ slR + sR) := by
  obtain ⟨slL, slR, hL0, hR0, hz, hL, hR⟩ :=
    m1_hi_cap_credits_gen h hlo hhi (le_refl 336) (le_refl 336) aL.bound aR.bound
  refine ⟨slL, slR, ⟨hL0, hR0, hz⟩, fun hu => aL.rawHi hu hL, ?_⟩
  intro hu
  simpa only [add_comm] using aR.rawHi hu (by simpa only [add_comm] using hR)

/-! ## Endpoint control normalization

Only exits to a junction normalize the terminal singleton. An open-six exit to a
mid-corner keeps its terminal column unchanged.
-/

def effectiveFirst : V10ColState → V10ColState
  | .st1L => .st1X
  | c => c

def effectiveLast : V10ColState → V10ColState
  | .st1R => .st1X
  | c => c

/-- The one-column case performs both endpoint normalizations. -/
def effectiveColumn (cols k : ℕ) (c : V10ColState) : V10ColState :=
  let c' := if k = 1 then effectiveFirst c else c
  if k = cols then effectiveLast c' else c'

theorem effectiveLast_ne_right (c : V10ColState) : effectiveLast c ≠ .st1R := by
  cases c <;> decide

theorem effectiveColumn_single (c : V10ColState) :
    effectiveColumn 1 1 c = effectiveLast (effectiveFirst c) := rfl

theorem effectiveLast_st2_iff (c : V10ColState) :
    effectiveLast c = .st2 ↔ c = .st2 := by cases c <;> decide

theorem effectiveLast_st3_iff (c : V10ColState) :
    effectiveLast c = .st3 ↔ c = .st3 := by cases c <;> decide

theorem effectiveLast_compatible (s : FrozenState) (c : V10ColState) :
    frozenCompatible s (effectiveLast c) = frozenCompatible s c := by
  cases c <;> simp [effectiveLast, frozenCompatible, frozenMulti, V10ColState.hasL]

theorem effectiveLast_entry (s : FrozenState) (k : ℕ) (c : V10ColState) :
    frozenEntry s k (effectiveLast c) = frozenEntry s k c := by
  cases c <;> simp [effectiveLast, frozenEntry, frozenMulti]

theorem effectiveLast_branches (s : FrozenState) (k : ℕ) (c : V10ColState) :
    frozenBranches s k (effectiveLast c) = frozenBranches s k c := by
  cases c <;> simp [effectiveLast, frozenBranches, frozenEntry, frozenMulti,
    V10ColState.hasL]

theorem effectiveLast_counters (s : FrozenState) (k : ℕ) (c : V10ColState)
    (b : FrozenBranch) :
    (frozenAdvance s k (effectiveLast c) b).rClosed = (frozenAdvance s k c b).rClosed ∧
    (frozenAdvance s k (effectiveLast c) b).rTele = (frozenAdvance s k c b).rTele ∧
    (frozenAdvance s k (effectiveLast c) b).has60 = (frozenAdvance s k c b).has60 ∧
    (frozenAdvance s k (effectiveLast c) b).leftBusy = (frozenAdvance s k c b).leftBusy ∧
    (frozenAdvance s k (effectiveLast c) b).age = (frozenAdvance s k c b).age := by
  cases c <;> simp [effectiveLast, frozenAdvance]

theorem effectiveLast_total (s : FrozenState) (k : ℕ) (c : V10ColState)
    (b : FrozenBranch) :
    (frozenAdvance s k (effectiveLast c) b).total = (frozenAdvance s k c b).total := by
  obtain ⟨h1, h2, h3, _, _⟩ := effectiveLast_counters s k c b
  simp only [FrozenState.total, h1, h2, h3]

theorem effectiveLast_flanks (s : FrozenState) (k cols : ℕ) (c : V10ColState)
    (b : FrozenBranch) :
    (frozenAdvance s k (effectiveLast c) b).leftFree cols =
      (frozenAdvance s k c b).leftFree cols ∧
    (frozenAdvance s k (effectiveLast c) b).rightFree cols =
      (frozenAdvance s k c b).rightFree cols := by
  cases c <;> simp [effectiveLast, frozenAdvance, FrozenState.leftFree,
    FrozenState.rightFree]

/-- The terminal renaming is accepted by the same finite transition relation. -/
theorem effectiveLast_transition {cap : ℕ} {s s' : FrozenState} {k : ℕ}
    {c : V10ColState} {b : FrozenBranch}
    (h : (b, s') ∈ frozenTransitions cap s k c) :
    (b, frozenNormalize cap (frozenAdvance s k (effectiveLast c) b)) ∈
      frozenTransitions cap s k (effectiveLast c) := by
  unfold frozenTransitions at h ⊢
  rw [effectiveLast_compatible, effectiveLast_branches]
  split_ifs at h ⊢ with hc
  · obtain ⟨b', hb', he⟩ := List.mem_map.mp h
    have he' := (Prod.mk.inj he).1
    subst b'
    obtain ⟨hb, hbudget⟩ := List.mem_filter.mp hb'
    apply List.mem_map.mpr
    refine ⟨b, List.mem_filter.mpr ⟨hb, ?_⟩, rfl⟩
    simpa only [effectiveLast_total] using hbudget
  · simp at h

/-! ## The absorbed seven-edge LR case -/

/-- Exact updated `r0` predicate, on the shared frozen control fields. -/
def H1R0Control (D : ℕ) (s : FrozenState) : Prop :=
  s.total = 0 ∨ (D = 7 ∧ s.total = 1 ∧ s.leftBusy = true ∧
    ¬ (2 ≤ s.age ∧ s.prev = .st2))

/-- The former LR case is included, without any assumption on its DP close score. -/
theorem h1_r0_absorbs_lr {s : FrozenState} (ht : s.total = 1)
    (hl : s.leftBusy = true) (hr : ¬ (2 ≤ s.age ∧ s.prev = .st2)) :
    H1R0Control 7 s := Or.inr ⟨rfl, ht, hl, hr⟩

theorem h1_r0_away_from_seven {D : ℕ} {s : FrozenState} (hD : D ≠ 7) :
    H1R0Control D s ↔ s.total = 0 := by simp [H1R0Control, hD]

/-- The geometric predicate for the updated canonical class 15. -/
def C7H1R0Semantics (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop :=
  CleanStrip C r ∧ intLen C r = 7 ∧ hReal C r = 1 ∧
    H1R0Control 7 (v10RawState C r 4)

/-- Convert the executor's clean-strip hypothesis into the structural family. -/
theorem cleanStrip_family (hS : CleanStrip C r) (hD : 2 ≤ intLen C r) :
    IntervalNodeFamily C r .cleanStrip := by
  refine .cleanStrip hD ?_ ?_
  · intro j
    exact hS.hdeg (j.val + 1) (by omega) (by have := j.isLt; omega)
  · intro j
    exact hS.htri j j.isLt

/-- Explicit record for canonical 15 and either of its high-turn lifts. -/
noncomputable def c7H1Record (sid : ℕ) (Δ : ℤ) : V10ClassRecord :=
  ⟨mkClassV9 sid 300 Δ [(0, Δ)] .none .none 0 0 ∅ ∅ false false false 1 1
    ⟨300 + Δ, 600 + Δ, 7, false, true, true, true, false⟩, 0, Δ⟩

/-- No control distinction enters the geometric certificate for these no-flank records. -/
theorem c7H1Record_classOK (hS : CleanStrip C r) (hD : intLen C r = 7)
    (hh : 1 ≤ hReal C r) {sid : ℕ} {Δ : ℤ} (hΔ : 0 ≤ Δ) (hΔhi : Δ ≤ 600)
    (hlo : ((300 + Δ : ℤ) : ℝ) * ddeg ≤ intTEff C r)
    (hhi : intTEff C r ≤ ((600 + Δ : ℤ) : ℝ) * ddeg) :
    ClassV9OK C r (c7H1Record sid Δ).cls := by
  have hfam := cleanStrip_family hS (by omega)
  have hz : V9Cert C r 300 .none .none 0 0 ∅ ∅ := by
    have h := family_zoneCert_hReal hfam hh
    simpa [FamilyTag.baseW] using V9Cert.of_zone h
  refine hz.classOK hΔ (realBinsCover_single hΔ) ?_ (by omega) (by omega) ?_
    (fun _ => family_leftAnchorOK hfam rfl) (fun _ => family_rightAnchorOK hfam rfl)
  · simpa using hlo
  · intro _
    apply intervalNodeOK_of_flags
    · exact allTri_flags (by omega) (fun j => hS.htri j j.isLt)
    · rfl
    · norm_num
    · exact hD.ge
    · exact hlo
    · exact hhi
    · exact fun _ => hS.hT

theorem c7H1Record_bin {sid : ℕ} {Δ : ℤ} (hΔ : 0 ≤ Δ) :
    FlankBinOK (c7H1Record sid Δ).cls.Δ (c7H1Record sid Δ).bLo
      (c7H1Record sid Δ).bHi (c7H1Record sid Δ).cls.slL :=
  flankBinOK_full hΔ le_rfl

/-- At exactly one real defect, the clean interval belongs to the base lift 15. -/
theorem c7H1R0_classification (h : C7H1R0Semantics C r) :
    ClassV9OK C r (c7H1Record 15 0).cls ∧
      FlankBinOK (c7H1Record 15 0).cls.Δ (c7H1Record 15 0).bLo
        (c7H1Record 15 0).bHi (c7H1Record 15 0).cls.slL ∧
      v10DPCanon (c7H1Record 15 0).cls.nodeId = 15 := by
  obtain ⟨hS, hD, hh, _⟩ := h
  have hfam := cleanStrip_family hS (by omega)
  have hc := cleanConc_lt_hReal_succ C r
  rw [cleanStrip_cleanConc_eq hfam, hh] at hc
  have hlo := (cleanStrip_le_hReal_iff hfam 1).mp hh.ge
  refine ⟨c7H1Record_classOK hS hD hh.ge (by norm_num) (by norm_num) ?_ ?_,
    c7H1Record_bin (by norm_num), ?_⟩
  · simpa using hlo
  · norm_num at hc ⊢
    linarith
  · exact v10ExpectedMeta_c7_canon.1

/-! ## Localized clean-strip credit accounting -/

/-- The age cap in the frozen control is three; the required one-step bound is
`age' ≤ age + 1`, together with the reachable lower bound `-1 ≤ age`. -/
theorem frozenBranch_age_cases {s : FrozenState} {k : ℕ} {c : V10ColState} {b : FrozenBranch}
    (hb : b ∈ frozenBranches s k c) :
    b.age = (frozenEntry s k c).age ∨ b.age = 0 ∨ b.age = -1 := by
  unfold frozenBranches at hb
  dsimp only at hb
  split_ifs at hb <;> simp_all <;> aesop

theorem frozenEntry_age_lower (s : FrozenState) (k : ℕ) (c : V10ColState)
    (ha : -1 ≤ s.age) : -1 ≤ (frozenEntry s k c).age := by
  unfold frozenEntry FrozenState.ageStep
  split_ifs <;> dsimp only <;> omega

theorem frozenEntry_age_step (s : FrozenState) (k : ℕ) (c : V10ColState)
    (ha : -1 ≤ s.age) (ht : s.total = 1) : (frozenEntry s k c).age ≤ s.age + 1 := by
  unfold frozenEntry FrozenState.ageStep
  split_ifs <;> dsimp only <;> omega

theorem frozenBranch_age_lower {s : FrozenState} {k : ℕ} {c : V10ColState} {b : FrozenBranch}
    (hb : b ∈ frozenBranches s k c) (ha : -1 ≤ s.age) : -1 ≤ b.age := by
  rcases frozenBranch_age_cases hb with he | he | he
  · rw [he]; exact frozenEntry_age_lower s k c ha
  · rw [he]; norm_num
  · rw [he]

theorem frozenBranch_age_step {s : FrozenState} {k : ℕ} {c : V10ColState} {b : FrozenBranch}
    (hb : b ∈ frozenBranches s k c) (ha : -1 ≤ s.age) (ht : s.total = 1) :
    b.age ≤ s.age + 1 := by
  rcases frozenBranch_age_cases hb with he | he | he
  · rw [he]; exact frozenEntry_age_step s k c ha ht
  · rw [he]; omega
  · rw [he]; omega

theorem frozenBranch_busy_mono {s : FrozenState} {k : ℕ} {c : V10ColState} {b : FrozenBranch}
    (hb : b ∈ frozenBranches s k c) (hn : b.busy = false) : s.leftBusy = false := by
  unfold frozenBranches at hb
  dsimp only at hb
  split_ifs at hb <;> simp_all [frozenEntry] <;> aesop

theorem v10RawState_age_lower (hS : CleanStrip C r) (n : ℕ)
    (hend : n + 3 ≤ intLen C r) : -1 ≤ (v10RawState C r n).age := by
  induction n with
  | zero => norm_num [v10RawState, frozenInit]
  | succ n ih =>
    exact frozenBranch_age_lower (v10RawBranch_spec hS hend).1 (ih (by omega))

/-- Under the one-defect budget, a live singleton chain began at an actual two-upper column. -/
theorem v10RawState_oneX_companion (hS : CleanStrip C r) (hh : hReal C r ≤ 1)
    (n : ℕ) (hend : n + 3 ≤ intLen C r)
    (hx : (v10RawState C r n).inOneX ≠ 0) :
    ∃ a : ℕ, 1 ≤ a ∧ a < n + 1 ∧ v10ColState C r a = .st2 ∧
      (∀ m, a < m → m ≤ n + 1 → v10ColState C r m = .st1X) ∧
      ((v10RawState C r n).inOneX = 2 → 3 ≤ a) := by
  induction n with
  | zero => simp [v10RawState, frozenInit] at hx
  | succ n ih =>
    have hc : v10ColState C r (n + 2) = .st1X := by
      by_contra hn
      simp [v10RawState, frozenAdvance, frozenNextOneX, hn] at hx
    have he : (v10RawState C r (n + 1)).inOneX =
        if frozenMulti (v10ColState C r (n + 1)) then
          (if n + 1 ≤ 2 then 1 else 2) else (v10RawState C r n).inOneX := by
      simp only [v10RawState, frozenAdvance, frozenNextOneX, hc, ite_true]
      rw [← v10RawState_prev n, show n + 2 - 1 = n + 1 by omega]
    by_cases hm : frozenMulti (v10ColState C r (n + 1)) = true
    · have hp : v10ColState C r (n + 1) = .st2 := by
        have hn := no_st3_of_hReal_le_one hS hh (by omega : 1 ≤ n + 1) (by omega)
        simpa only [frozenMulti, decide_eq_true_eq, hn, or_false] using hm
      refine ⟨n + 1, by omega, by omega, hp, ?_, ?_⟩
      · intro m hma hmn
        have : m = n + 2 := by omega
        simpa only [this] using hc
      · rw [he, ite_eq_left hm]
        split_ifs <;> norm_num; omega
    · have hx0 : (v10RawState C r n).inOneX ≠ 0 := by
        rwa [he, ite_eq_right hm] at hx
      obtain ⟨a, ha, han, hp, hmid, hflag⟩ := ih (by omega) hx0
      refine ⟨a, ha, by omega, hp, ?_, ?_⟩
      · intro m ham hmn
        by_cases heq : m = n + 2
        · simpa only [heq] using hc
        · exact hmid m ham (by omega)
      · simpa only [he, ite_eq_right hm] using hflag

theorem frozenBranch_age_first {s : FrozenState} {k : ℕ} {c : V10ColState} {b : FrozenBranch}
    (hb : b ∈ frozenBranches s k c) (ht : s.total = 0) : b.age ≤ 0 := by
  have he : (frozenEntry s k c).age ≤ 0 := by
    simp only [frozenEntry, FrozenState.ageStep, ht]
    split_ifs <;> norm_num at *
  rcases frozenBranch_age_cases hb with hh | hh | hh <;> rw [hh] <;> omega

/-- The first one-defect event has exactly one of the four supported local shapes. -/
def FirstDefectShape (s : FrozenState) (k : ℕ) (c : V10ColState) (b : FrozenBranch) : Prop :=
  (0 < s.inOneX.val ∧ c = .st2 ∧ (b.busy = false → s.inOneX = 2)) ∨
  (s.prevPrev = .st2 ∧ s.prev = .st1L ∧ c = .st2 ∧ s.reqNext = false ∧
    (b.busy = false → 5 ≤ k)) ∨
  (s.prev = .st2 ∧ c = .st2 ∧ b.budget = .absent ∧ (b.busy = false → 4 ≤ k)) ∨
  (s.prevPrev = .st2 ∧ s.prev = .st1R ∧ c = .st2 ∧ b.uS = false ∧
    (b.busy = false → 5 ≤ k))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem frozenBranch_first_defect {s : FrozenState} {k : ℕ} {c : V10ColState} {b : FrozenBranch}
    (hx : s.OneXValid) (hp3 : s.prev ≠ .st3) (hc3 : c ≠ .st3)
    (hb : b ∈ frozenBranches s k c) (ht : s.total = 0)
    (ht' : (frozenAdvance s k c b).total = 1) : FirstDefectShape s k c b := by
  have hrc : s.rClosed = 0 := by unfold FrozenState.total at ht; omega
  have hrt : s.rTele = 0 := by unfold FrozenState.total runDefect at ht; omega
  have h60 : s.has60 = false := by
    cases hh : s.has60 <;> simp_all [FrozenState.total, runDefect]
  have hc0 : c ≠ .st0 := by
    intro he
    subst c
    have heq : (frozenAdvance s k .st0 b).total = s.total := by
      simp [frozenAdvance, FrozenState.total, runDefect]
    rw [heq, ht] at ht'
    contradiction
  have hmulti : frozenMulti c = true := by
    by_contra hn
    have hq := frozenBranch_quiet hc0 (Bool.eq_false_iff.mpr hn) hb
      (fun hp => (hp3 hp).elim)
    simp [frozenAdvance, FrozenState.total, runDefect, hc0, hrc, hrt, h60, hq.1, hq.2.1] at ht'
  have hc : c = .st2 := by simpa only [frozenMulti, decide_eq_true_eq, hc3, or_false] using hmulti
  subst c
  have hx0 : s.prev ≠ .st1X → s.inOneX.val = 0 := by
    intro hn
    by_contra hz
    exact hn (hx (by omega))
  have hlt := s.inOneX.isLt
  cases hp : s.prev
  all_goals simp only [hp, frozenBranches, V10ColState.hasR, V10ColState.hasL,
    reduceCtorEq, and_true, and_false,
    ite_true, ite_false, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  all_goals (try split_ifs at hb) <;>
    simp_all [FirstDefectShape, frozenEntry, frozenMulti, frozenAdvance, FrozenState.total,
      runDefect, FrozenBudget.exists]
  all_goals aesop (config := { terminal := false, warnOnNonterminal := false })
  all_goals omega

set_option maxHeartbeats 800000 in
/-- The first real-defect event has a geometric support ending at its current column. -/
theorem v10_first_defect_support (hS : CleanStrip C r) (hh : hReal C r ≤ 1)
    {n : ℕ} (hend : n + 4 ≤ intLen C r)
    (ht : (v10RawState C r n).total = 0)
    (ht' : (v10RawState C r (n + 1)).total = 1) :
    ∃ S : Finset (Fin (intLen C r - 1)), ConcCredit C r S (300 * ddeg) ∧
      ∀ i ∈ S, ((v10RawState C r (n + 1)).leftBusy = false → 2 ≤ i.val) ∧
        (i.val : ℤ) + (v10RawState C r (n + 1)).age ≤ (n + 2 : ℤ) := by
  obtain ⟨hb, hr⟩ := v10RawBranch_spec hS hend
  have ha : (v10RawState C r (n + 1)).age ≤ 0 := frozenBranch_age_first hb ht
  have hshape := frozenBranch_first_defect (v10RawState_oneXValid n)
    (by rw [v10RawState_prev]; exact no_st3_of_hReal_le_one hS hh (by omega) (by omega))
    (no_st3_of_hReal_le_one hS hh (by omega) hend) hb ht ht'
  have hback : (v10RawState C r n).prevPrev = .st2 →
      1 ≤ n ∧ v10ColState C r n = .st2 := by
    intro h
    cases n with
    | zero => simp [v10RawState, frozenInit] at h
    | succ n => exact ⟨by omega, by simpa only [v10RawState_prevPrev] using h⟩
  have hwindow : ∀ lo len, lo + len ≤ n + 3 →
      ((v10RawState C r (n + 1)).leftBusy = false → 2 ≤ lo) →
      ConcCredit C r (win C r lo len) (300 * ddeg) →
      ∃ S : Finset (Fin (intLen C r - 1)), ConcCredit C r S (300 * ddeg) ∧
        ∀ i ∈ S, ((v10RawState C r (n + 1)).leftBusy = false → 2 ≤ i.val) ∧
          (i.val : ℤ) + (v10RawState C r (n + 1)).age ≤ (n + 2 : ℤ) := by
    intro lo len hhi hlo hc
    refine ⟨win C r lo len, hc, ?_⟩
    intro i hi
    obtain ⟨hloi, hhii⟩ := mem_win.mp hi
    exact ⟨fun h => le_trans (hlo h) hloi, by omega⟩
  rcases hshape with hchain | hleft | hfree | hright
  · obtain ⟨a, ha1, han, hfirst, hmid, hflag⟩ :=
      v10RawState_oneX_companion hS hh n (by omega) (by
        intro hz; simp [hz] at hchain)
    have he1 : a - 1 + 1 = a := by omega
    have he2 : a - 1 + (n + 2 - a) + 1 = n + 2 := by omega
    have hc := v10_oneX_chain_credit hS (lo := a - 1) (n := n + 2 - a)
      (by omega) (by omega) (by simpa only [he1] using hfirst)
      (by simpa only [he2] using hchain.2.1) (by
        intro k hk0 hkn
        exact hmid _ (by omega) (by omega))
    apply hwindow (a - 1) (n + 2 - a + 2) (by omega) ?_ hc
    intro hbusy
    have hf := hflag (hchain.2.2 hbusy)
    omega
  · obtain ⟨hp0, hp, hc, hreq, hbusy⟩ := hleft
    obtain ⟨hn, hp0⟩ := hback hp0
    have hp : v10ColState C r (n + 1) = .st1L := by
      simpa only [v10RawState_prev] using hp
    have hstar : (v10RouteAt C r n).uR = false :=
      (v10RawState_reqRoute hS hn (by omega)).symm.trans hreq
    obtain ⟨hm, he, hsep⟩ := v10RouteAt_left_escape hS hn (by omega) hp0 hp
      (by simp [frozenMulti, hc]) hstar
    obtain ⟨A, hA⟩ := v10ChosenSpan_exists hS hn (by omega)
      (v10_positive_of_slot (Or.inl (by rw [hp0]; rfl)))
    obtain ⟨B, hB⟩ := v10ChosenSpan_exists hS (by omega : 1 ≤ n + 2) hend
      (v10_positive_of_slot (Or.inl (by rw [hc]; rfl)))
    have hsep : dist (mergedApex C r n) B.l ≠ 1 := by
      simpa only [v10LeftPoint, hB, Option.map_some, Option.getD_some] using hsep
    have hc' := v10_left_escape_credit hS hn hend A
      B hp0 hc hm he hsep
    apply hwindow (n - 1) 4 (by omega) ?_ hc'
    intro hh
    have := hbusy hh
    omega
  · obtain ⟨hp, hc, hbudget, hbusy⟩ := hfree
    have hp : v10ColState C r (n + 1) = .st2 := by
      simpa only [v10RawState_prev] using hp
    have hbudget' : (v10RouteAt C r (n + 1)).budget = .absent := by
      rw [← hr]; exact hbudget
    have hm : ¬ MergedAt C r (n + 1) := by
      intro hm
      have he := (v10RouteAt_exists_iff (n + 1)).mpr hm
      simp [hbudget', FrozenBudget.exists] at he
    have hf := freePairAt_of_st2_not_merged hS (by omega : 1 ≤ n + 1)
      (by omega) hp hc hm
    simp only [Nat.add_sub_cancel] at hf
    have hcredit := (concCredit_freePair (by omega : n + 3 ≤ intLen C r - 1) hf).mono
      (by nlinarith [ddeg_pos] : 300 * ddeg ≤ 335 * ddeg)
    apply hwindow n 3 (by omega) ?_ hcredit
    intro hh
    have := hbusy hh
    omega
  · obtain ⟨hp0, hp, hc, hstar, hbusy⟩ := hright
    obtain ⟨hn, hp0⟩ := hback hp0
    have hp : v10ColState C r (n + 1) = .st1R := by
      simpa only [v10RawState_prev] using hp
    have hstar' : (v10RouteAt C r (n + 1)).uS = false := by
      rw [← hr]; exact hstar
    obtain ⟨hm, he, hsep⟩ := v10RouteAt_right_escape hS (by omega : 1 ≤ n + 1)
      (by omega) (by simpa only [Nat.add_sub_cancel] using hp0) hp hc hstar'
    obtain ⟨A, hA⟩ := v10ChosenSpan_exists hS hn (by omega)
      (v10_positive_of_slot (Or.inl (by rw [hp0]; rfl)))
    obtain ⟨B, hB⟩ := v10ChosenSpan_exists hS (by omega : 1 ≤ n + 2) hend
      (v10_positive_of_slot (Or.inl (by rw [hc]; rfl)))
    have hsep : dist (mergedApex C r (n + 1)) A.s ≠ 1 := by
      change dist (mergedApex C r (n + 1)) (v10RightPoint C r n) ≠ 1 at hsep
      simpa only [v10RightPoint, hA, Option.map_some,
        Option.getD_some] using hsep
    have hcredit := v10_right_escape_credit hS hn hend A
      B hp0 hc hm he hsep
    apply hwindow (n - 1) 4 (by omega) ?_ hcredit
    intro hh
    have := hbusy hh
    omega

/-- Once the first defect is found its original support remains valid, including
an overlapping telescoping escape that adds no further real defect. -/
theorem v10_h1_support (hS : CleanStrip C r) (hh : hReal C r ≤ 1)
    (n : ℕ) (hend : n + 3 ≤ intLen C r) (ht : (v10RawState C r n).total = 1) :
    ∃ S : Finset (Fin (intLen C r - 1)), ConcCredit C r S (300 * ddeg) ∧
      ∀ i ∈ S, ((v10RawState C r n).leftBusy = false → 2 ≤ i.val) ∧
        (i.val : ℤ) + (v10RawState C r n).age ≤ (n + 1 : ℤ) := by
  induction n with
  | zero =>
    have hn := no_st3_of_hReal_le_one hS hh (by omega : 1 ≤ 1) (by omega)
    simp [v10RawState, frozenInit, FrozenState.total, runDefect, V10ColState.is3, hn] at ht
  | succ n ih =>
    have hle := (v10_full_raw_rdef_le_hReal hS n (by omega)).trans hh
    rcases (by omega : (v10RawState C r n).total = 0 ∨
      (v10RawState C r n).total = 1) with hz | ho
    · exact v10_first_defect_support hS hh (by omega) hz ht
    · obtain ⟨S, hScredit, hs⟩ := ih (by omega) ho
      obtain ⟨hb, _⟩ := v10RawBranch_spec hS (n := n) (by omega)
      have ha := frozenBranch_age_step hb (v10RawState_age_lower hS n (by omega)) ho
      change (v10RawState C r (n + 1)).age ≤ (v10RawState C r n).age + 1 at ha
      refine ⟨S, hScredit, ?_⟩
      intro i hi
      obtain ⟨hl, hr⟩ := hs i hi
      refine ⟨fun h => hl (frozenBranch_busy_mono hb h), ?_⟩
      omega

/-- The retained support avoids both active free flanks at the final column. -/
theorem v10_h1_interior_credit (hS : CleanStrip C r) (hh : hReal C r ≤ 1)
    (hD : 3 ≤ intLen C r)
    (ht : (v10RawState C r (intLen C r - 3)).total = 1) :
    let s := v10RawState C r (intLen C r - 3)
    let L := if s.leftFree (intLen C r - 2) then 2 else 0
    let R := if s.rightFree (intLen C r - 2) then intLen C r - 3 else intLen C r - 1
    IntCreditV9 C r L (R - L) (300 * ddeg) := by
  dsimp only
  obtain ⟨S, hc, hs⟩ := v10_h1_support hS hh (intLen C r - 3) (by omega) ht
  refine ⟨S, ?_, hc⟩
  intro i hi
  obtain ⟨hl, hr⟩ := hs i hi
  apply mem_win.mpr
  have hiD := i.isLt
  by_cases hlf : (v10RawState C r (intLen C r - 3)).leftFree (intLen C r - 2) = true
  · have hbusy : (v10RawState C r (intLen C r - 3)).leftBusy = false := by
      have h := hlf
      simp only [FrozenState.leftFree, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact h.2
    have hi2 := hl hbusy
    rw [ite_eq_left hlf]
    by_cases hrf : (v10RawState C r (intLen C r - 3)).rightFree (intLen C r - 2) = true
    · have hage : 2 ≤ (v10RawState C r (intLen C r - 3)).age := by
        have h := hrf
        simp only [FrozenState.rightFree, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq, ht, Nat.one_ne_zero, false_or] at h
        exact h.2
      rw [ite_eq_left hrf]
      constructor <;> omega
    · rw [ite_eq_right hrf]
      constructor <;> omega
  · rw [ite_eq_right hlf]
    by_cases hrf : (v10RawState C r (intLen C r - 3)).rightFree (intLen C r - 2) = true
    · have hage : 2 ≤ (v10RawState C r (intLen C r - 3)).age := by
        have h := hrf
        simp only [FrozenState.rightFree, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq, ht, Nat.one_ne_zero, false_or] at h
        exact h.2
      rw [ite_eq_left hrf]
      constructor <;> omega
    · rw [ite_eq_right hrf]
      constructor <;> omega

/-- An unbusy final prefix was unbusy already at initialization. -/
theorem v10RawState_leftBusy_initial (hS : CleanStrip C r) (n : ℕ)
    (hend : n + 3 ≤ intLen C r) (hb : (v10RawState C r n).leftBusy = false) :
    v10ColState C r 1 = .st2 := by
  induction n with
  | zero => simpa [v10RawState, frozenInit] using hb
  | succ n ih =>
    have hm := (v10RawBranch_spec hS (n := n) (by omega)).1
    exact ih (by omega) (frozenBranch_busy_mono hm hb)

/-- The control left-free flag supplies the exact two-upper geometric flank. -/
theorem v10RawState_leftFree_flank (hS : CleanStrip C r) (n : ℕ)
    (hend : n + 3 ≤ intLen C r)
    (hf : (v10RawState C r n).leftFree (intLen C r - 2) = true) :
    v10ColState C r 1 = .st2 ∧ LFreeAt C r := by
  have hb : (v10RawState C r n).leftBusy = false := by
    simp only [FrozenState.leftFree, Bool.and_eq_true, Bool.not_eq_true'] at hf
    exact hf.2
  have hs := v10RawState_leftBusy_initial hS n hend hb
  exact ⟨hs, lFreeAt_of_st2 hS (by omega) hs⟩

/-- The final control right-free flag supplies the exact two-upper geometric flank. -/
theorem v10RawState_rightFree_flank (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
    (hf : (v10RawState C r (intLen C r - 3)).rightFree (intLen C r - 2) = true) :
    v10ColState C r (intLen C r - 2) = .st2 ∧
      RFreeAt C r (intLen C r - 3) := by
  have hp : (v10RawState C r (intLen C r - 3)).prev = .st2 := by
    simp only [FrozenState.rightFree, Bool.and_eq_true, decide_eq_true_eq] at hf
    exact hf.1.2
  rw [v10RawState_prev, show intLen C r - 3 + 1 = intLen C r - 2 by omega] at hp
  refine ⟨hp, rFreeAt_of_st2 hS (by omega) ?_⟩
  simpa only [show intLen C r - 3 + 1 = intLen C r - 2 by omega] using hp

/-- A positive localized credit cannot occupy an empty interval. -/
theorem IntCreditV9.length_pos {lo len : ℕ} {c : ℝ}
    (hc : IntCreditV9 C r lo len c) (hpos : 0 < c) : 0 < len := by
  obtain ⟨S, hs, hc⟩ := hc
  by_contra hn
  have hl : len = 0 := by omega
  rw [hl, win_zero] at hs
  have he : S = ∅ := Finset.subset_empty.mp hs
  have hh := hc.2
  rw [he, Finset.sum_empty] at hh
  linarith

/-- The raw one-defect branch has positive room between its active free flanks. -/
theorem v10_h1_flank_room (hS : CleanStrip C r) (hh : hReal C r ≤ 1)
    (hD : 3 ≤ intLen C r)
    (ht : (v10RawState C r (intLen C r - 3)).total = 1) :
    (if (v10RawState C r (intLen C r - 3)).leftFree (intLen C r - 2) then 2 else 0) <
      (if (v10RawState C r (intLen C r - 3)).rightFree (intLen C r - 2)
        then intLen C r - 3 else intLen C r - 1) := by
  have h := IntCreditV9.length_pos (v10_h1_interior_credit hS hh hD ht)
    (by positivity : 0 < (300 : ℝ) * ddeg)
  omega

/-- All four one-defect event types give the same plain-flank certificate. The
localized support replaces the formerly required pointwise chord witness. -/
theorem h1_control_cert (hS : CleanStrip C r) (hh : hReal C r ≤ 1)
    (hD : 3 ≤ intLen C r)
    (ht : (v10RawState C r (intLen C r - 3)).total = 1)
    {tL tR : FlankTagV9} {lenR : ℕ} {eL aL eR aR : ℝ} {V U : Finset Plane}
    (hL : LFlankV9 C r tL
      (if (v10RawState C r (intLen C r - 3)).leftFree (intLen C r - 2) then 2 else 0)
      eL aL 0 V)
    (hR : RFlankV9 C r tR
      (if (v10RawState C r (intLen C r - 3)).rightFree (intLen C r - 2)
        then intLen C r - 3 else intLen C r - 1) lenR eR aR 0 U) :
    V9Cert C r 300 tL tR (expo eL 0) (expo eR 0) V U := by
  have hroom := v10_h1_flank_room hS hh hD ht
  exact v9Cert_plain (cleanStrip_family hS (by omega)) hL hR
    (v10_h1_interior_credit hS hh hD ht) (le_refl _) (by omega)
    (by simp only [FamilyTag.baseW]; push_cast; ring_nf; exact le_refl _)

/-- Exact record-to-metadata equations, including the chosen allocation bin. -/
structure V10RecordAgrees (q : V10ClassRecord) : Prop where
  hid : q.cls.nodeId < 510
  hW : q.cls.W_lo = (V10ExpectedMeta q.cls.nodeId).W_lo
  hΔ : q.cls.Δ = (V10ExpectedMeta q.cls.nodeId).hiT_delta
  hbLo : q.bLo = (V10ExpectedMeta q.cls.nodeId).bLo
  hbHi : q.bHi = (V10ExpectedMeta q.cls.nodeId).bHi
  hflL : q.cls.flL = (V10ExpectedMeta q.cls.nodeId).flL.tag
  hflR : q.cls.flR = (V10ExpectedMeta q.cls.nodeId).flR.tag
  hLA : q.cls.leftAnc = (V10ExpectedMeta q.cls.nodeId).leftAnc
  hRA : q.cls.rightAnc = (V10ExpectedMeta q.cls.nodeId).rightAnc
  hsink : q.cls.isSink = (V10ExpectedMeta q.cls.nodeId).isSink
  hgeom : q.cls.geom = (V10ExpectedMeta q.cls.nodeId).geom

set_option maxRecDepth 4000 in
theorem c7H1Record_agrees :
    V10RecordAgrees (c7H1Record 15 0) ∧
    V10RecordAgrees (c7H1Record 16 300) ∧
    V10RecordAgrees (c7H1Record 375 600) := by
  constructor
  · constructor <;> first | rfl | decide
  · constructor <;> constructor <;> first | rfl | decide

/-! ## Exact M1 catalog records -/

def m1BandId : M1Band → ℕ
  | .lo => 251 | .loT6 => 252 | .hi => 253 | .h3 => 95 | .s4 => 96 | .big => 363

def m1BandTag : M1Band → FlankTagV9
  | .lo | .loT6 => FlankTagV9.m1Lo
  | .hi => FlankTagV9.m1Hi
  | .h3 | .s4 => FlankTagV9.m1Zero
  | .big => .none

def m1BandUpper : M1Band → ℤ
  | .lo => 660 | .loT6 => 770 | .hi => 900 | .h3 => 1200 | .s4 => 1500 | .big => 3600

def m1BandGeom (b : M1Band) : GeomBlockSpec :=
  ⟨600 + b.dLo, m1BandUpper b, 1, decide (b ≠ .big), false, false,
    decide (b = .big), false⟩

noncomputable def m1ClassRecord (b : M1Band) (slL slR : ℝ) (uL uR : Bool) : V10ClassRecord :=
  ⟨mkClassV9 (m1BandId b) b.Wlo b.Δ [(0, b.Δ)] (m1BandTag b) (m1BandTag b)
    slL slR ∅ ∅ uL uR (decide (b = .big))
    (if b = .big then 0 else 2) (if b = .big then 0 else 2) (m1BandGeom b), 0, b.Δ⟩

set_option maxRecDepth 4000 in
theorem m1ClassRecord_agrees (b : M1Band) (slL slR : ℝ) (uL uR : Bool) :
    V10RecordAgrees (m1ClassRecord b slL slR uL uR) := by
  cases b <;> constructor <;> first | rfl | norm_num [m1ClassRecord, mkClassV9, m1BandId]

theorem m1ClassRecord_bin (b : M1Band) {slL slR : ℝ} (hL : 0 ≤ slL) (uL uR : Bool) :
    FlankBinOK (m1ClassRecord b slL slR uL uR).cls.Δ
      (m1ClassRecord b slL slR uL uR).bLo
      (m1ClassRecord b slL slR uL uR).bHi
      (m1ClassRecord b slL slR uL uR).cls.slL :=
  flankBinOK_full b.Δ_nonneg hL

/-- Every non-sink M1 band has the exact catalog geometry, independently of its neighbors. -/
theorem m1BandGeom_ok (h : IsM1Edge C r) {b : M1Band} (hb : b.In (m1Delta C r))
    (hne : b ≠ .big) : IntervalNodeOK C (m1BandGeom b) r := by
  have hf : IntervalFlags C r (m1BandGeom b).isM1 (m1BandGeom b).t0 (m1BandGeom b).tL := by
    simpa only [m1BandGeom, hne, ne_eq, not_false_eq_true, decide_true] using h.flags
  apply intervalNodeOK_of_flags (m1BandGeom b) hf rfl (show (1 : ℕ) ≤ 1 from le_rfl) h.1.ge
  · rw [h.intTEff_eq, pi_div_three_eq_ddeg]
    change (((600 + b.dLo : ℤ) : ℝ) * ddeg) ≤ _
    push_cast
    linarith [M1Band.dLo_le hb]
  · rw [h.intTEff_eq, pi_div_three_eq_ddeg]
    cases b <;> simp only [M1Band.In, m1BandGeom, m1BandUpper] at hb ⊢ <;>
      push_cast <;> first | contradiction | linarith [hb.2]
  · simp [m1BandGeom, hne]

/-- The zone allocation is the only numerical input required by the exact M1 record. -/
theorem m1ClassRecord_classOK (h : IsM1Edge C r) {b : M1Band}
    (hb : b.In (m1Delta C r)) {slL slR : ℝ}
    (hz : ZoneCert C r b.Wlo slL slR) (uL uR : Bool) :
    ClassV9OK C r (m1ClassRecord b slL slR uL uR).cls := by
  have hc : V9Cert C r b.Wlo (m1BandTag b) (m1BandTag b) slL slR ∅ ∅ := by
    refine ⟨hz, ?_, ?_⟩ <;> cases b <;> trivial
  apply hc.classOK b.Δ_nonneg (realBinsCover_single b.Δ_nonneg)
  · have ht := (m1_band_intTEff h hb).2
    cases b <;> exact ht
  · rw [← b.W_eq]; exact b.W_bounds.1
  · rw [← b.W_eq]; exact b.W_bounds.2
  · intro hn
    apply m1BandGeom_ok h hb
    exact of_decide_eq_false hn
  · cases b <;> norm_num
  · cases b <;> norm_num

/-- Raw edge inequalities and selectable reservation witnesses for a completed M1 record. -/
structure M1RecordSupply (C : OuterBoundary M.X) (rL r : Fin (numIntervals C))
    (left right : ClassV9) (q : V10ClassRecord) : Prop where
  rawL : q.cls.m1L = true →
    -((FlankTagV9.m1Cost left.flR q.cls.flL : ℤ) : ℝ) * ddeg ≤ left.slR + q.cls.slL
  rawR : q.cls.m1R = true →
    -((FlankTagV9.m1Cost right.flL q.cls.flR : ℤ) : ℝ) * ddeg ≤ q.cls.slR + right.slL
  brokenL : q.cls.m1L = false → FlankTagV9.m1Cost left.flR q.cls.flL < 0 →
    M1BrokenAt left.UR (cornerUpperL_gen C rL (intLen C rL - 3))
  brokenR : q.cls.m1R = false → FlankTagV9.m1Cost right.flL q.cls.flR < 0 →
    M1BrokenAt right.UL (cornerUpperR_gen C r)

structure V10RealizedRecord (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (q : V10ClassRecord) : Prop where
  ok : ClassV9OK C r q.cls
  agrees : V10RecordAgrees q
  bin : FlankBinOK q.cls.Δ q.bLo q.bHi q.cls.slL

/-- A complete M1 classification step from the two already-realized neighboring records.
No triangularity or raw M1 supply is assumed. -/
theorem exists_m1_class_record {rL : Fin (numIntervals C)}
    (hr : cycNext (numIntervals_pos C) rL = r) (h : IsM1Edge C r)
    (left right : ClassV9) (hL : ClassV9OK C rL left)
    (hR : ClassV9OK C (cycNext (numIntervals_pos C) r) right)
    (hρL : reserveOf left.flR ≤ 336) (hρR : reserveOf right.flL ≤ 336) :
    ∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ M1RecordSupply C rL r left right q ∧
      ∃ b : M1Band, b.In (m1Delta C r) ∧ q.cls.nodeId = m1BandId b := by
  obtain ⟨b, hb⟩ := M1Band.exists_in h.m1Delta_nonneg
  by_cases hsmall : m1Delta C r ≤ 300 * ddeg
  · have hd : m1Delta C r ≤ Real.pi / 3 := by
      rw [pi_div_three_eq_ddeg]; linarith [ddeg_pos]
    obtain ⟨aL⟩ := m1_allocate_left_of_flank hr h hd hL.hzone.hR0 hρL hL.hflR
    obtain ⟨aR⟩ := m1_allocate_right_of_flank h hd hR.hzone.hL0 hρR hR.hflL
    have low (b' : M1Band) (hband : b'.In (m1Delta C r))
        (hlo : b' = .lo ∨ b' = .loT6) :
        ∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ M1RecordSupply C rL r left right q ∧
          ∃ b : M1Band, b.In (m1Delta C r) ∧ q.cls.nodeId = m1BandId b := by
      have h170 : m1Delta C r ≤ 170 * ddeg := by
        rcases hlo with rfl | rfl <;> simp only [M1Band.In] at hband <;> linarith [ddeg_pos]
      obtain ⟨sL, sR, hz, hrL, hrR⟩ := m1_allocate_low h h170 aL aR
      have hw : b'.Wlo = 0 := by rcases hlo with rfl | rfl <;> rfl
      have ht : m1BandTag b' = FlankTagV9.m1Lo := by rcases hlo with rfl | rfl <;> rfl
      refine ⟨m1ClassRecord b' sL sR aL.unbroken aR.unbroken,
        ⟨m1ClassRecord_classOK h hband (hw.symm ▸ hz) _ _,
          m1ClassRecord_agrees _ _ _ _ _, m1ClassRecord_bin b' hz.hL0 _ _⟩,
        ?_, b', hband, rfl⟩
      refine ⟨?_, ?_, fun hu _ => aL.broken hu, fun hu _ => aR.broken hu⟩
      · simpa only [m1ClassRecord, mkClassV9, ht] using hrL
      · simpa only [m1ClassRecord, mkClassV9, ht] using hrR
    cases b with
    | lo => exact low .lo hb (Or.inl rfl)
    | loT6 => exact low .loT6 hb (Or.inr rfl)
    | hi =>
      obtain ⟨sL, sR, hz, hrL, hrR⟩ := m1_allocate_high h hb.1 hb.2.le aL aR
      refine ⟨m1ClassRecord .hi sL sR aL.unbroken aR.unbroken,
        ⟨m1ClassRecord_classOK h hb hz _ _, m1ClassRecord_agrees _ _ _ _ _,
          m1ClassRecord_bin .hi hz.hL0 _ _⟩,
        ⟨hrL, hrR, fun hu _ => aL.broken hu, fun hu _ => aR.broken hu⟩, .hi, hb, rfl⟩
    | h3 =>
      have hz := m1_band_zoneCert h hb
      refine ⟨m1ClassRecord .h3 0 0 false false,
        ⟨m1ClassRecord_classOK h hb hz _ _, m1ClassRecord_agrees _ _ _ _ _,
          m1ClassRecord_bin .h3 le_rfl _ _⟩, ?_, .h3, hb, rfl⟩
      refine ⟨by simp [m1ClassRecord, mkClassV9], by simp [m1ClassRecord, mkClassV9], ?_, ?_⟩
      · intro _ hc
        have hz (t : FlankTagV9) : FlankTagV9.m1Cost t FlankTagV9.m1Zero = 0 := by
          cases t <;> rfl
        change FlankTagV9.m1Cost left.flR FlankTagV9.m1Zero < 0 at hc
        rw [hz] at hc; omega
      · intro _ hc
        have hz (t : FlankTagV9) : FlankTagV9.m1Cost t FlankTagV9.m1Zero = 0 := by
          cases t <;> rfl
        change FlankTagV9.m1Cost right.flL FlankTagV9.m1Zero < 0 at hc
        rw [hz] at hc; omega
    | s4 => have := hb.1; linarith [ddeg_pos]
    | big => change 900 * ddeg ≤ m1Delta C r at hb; linarith [ddeg_pos]
  · have h300 := lt_of_not_ge hsmall
    have hlarge : b = .h3 ∨ b = .s4 ∨ b = .big := by
      cases b <;> simp only [M1Band.In] at hb <;>
        first | (solve | simp) | linarith [hb.2, ddeg_pos]
    have hw : b.Wlo = b.W := by rcases hlarge with rfl | rfl | rfl <;> rfl
    have hz : ZoneCert C r b.Wlo 0 0 := hw.symm ▸ m1_band_zoneCert h hb
    have hc (t : FlankTagV9) : FlankTagV9.m1Cost t (m1BandTag b) = 0 := by
      rcases hlarge with rfl | rfl | rfl <;> cases t <;> rfl
    refine ⟨m1ClassRecord b 0 0 false false,
      ⟨m1ClassRecord_classOK h hb hz _ _, m1ClassRecord_agrees _ _ _ _ _,
        m1ClassRecord_bin b le_rfl _ _⟩, ?_, b, hb, rfl⟩
    refine ⟨by simp [m1ClassRecord, mkClassV9], by simp [m1ClassRecord, mkClassV9], ?_, ?_⟩
    · intro _ hn
      change FlankTagV9.m1Cost left.flR (m1BandTag b) < 0 at hn
      rw [hc] at hn; omega
    · intro _ hn
      change FlankTagV9.m1Cost right.flL (m1BandTag b) < 0 at hn
      rw [hc] at hn; omega

/-- Valid costs distinguish active selectable flanks from absent flanks. -/
def V10FlankMeta.Valid : V10FlankMeta → Prop
  | .none | .plain => True
  | .oneTau c | .twoTau c => c < 0
  | .m1 b t => b ≤ 0 ∧ t ≤ 0

instance (m : V10FlankMeta) : Decidable m.Valid := by
  cases m <;> unfold V10FlankMeta.Valid <;> infer_instance

def V10NodeMeta.EdgeCoherent (m : V10NodeMeta) : Prop :=
  m.flL.Valid ∧ m.flR.Valid ∧
    m.flL.tag.isM1 = m.isM1 ∧ m.flR.tag.isM1 = m.isM1 ∧
    m.rhoL = m.bHi ∧ m.rhoR = m.hiT_delta - m.bLo ∧
    0 ≤ m.rhoL ∧ 0 ≤ m.rhoR

instance (m : V10NodeMeta) : Decidable m.EdgeCoherent := by
  unfold V10NodeMeta.EdgeCoherent
  infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem v10ExpectedMeta_edgeCoherent (i : Fin 510) :
    (V10ExpectedMeta i).EdgeCoherent := by
  revert i
  decide

/-- Exact table-side junction function, independent of any certificate edge list. -/
def v10ExpectedEdge (mi mj : V10NodeMeta) (em : Nat) : Option Int :=
  if mi.isM1 && mj.isM1 then none
  else
    let adj (w : Int) : Int :=
      if w < 0 then
        let w' := w + mi.rhoR + mj.rhoL
        if w' ≥ 0 then 0 else w'
      else w
    match mi.flR, mj.flL with
    | .plain, .plain =>
      if em == 1 then some 0 else if em == 0 then some (adj (-335)) else none
    | .plain, .oneTau c =>
      if c < 0 then (if em == 1 then some 0 else if em == 0 then some (adj c) else none)
      else (if em == 0 then some 0 else none)
    | .oneTau c, .plain =>
      if c < 0 then (if em == 1 then some 0 else if em == 0 then some (adj c) else none)
      else (if em == 0 then some 0 else none)
    | .plain, .twoTau c =>
      if c < 0 then (if em == 1 then some 0 else if em == 0 then some (adj c) else none)
      else (if em == 0 then some 0 else none)
    | .twoTau c, .plain =>
      if c < 0 then (if em == 1 then some 0 else if em == 0 then some (adj c) else none)
      else (if em == 0 then some 0 else none)
    | .plain, .m1 brk _ =>
      if brk < 0 then (if em == 2 then some 0 else if em == 0 then some (adj brk) else none)
      else (if em == 0 then some 0 else none)
    | .m1 brk _, .plain =>
      if brk < 0 then (if em == 2 then some 0 else if em == 0 then some (adj brk) else none)
      else (if em == 0 then some 0 else none)
    | .oneTau c, .m1 _ t1 =>
      if c < 0 && t1 < 0 then (if em == 2 then some 0 else if em == 0 then some (adj t1) else none)
      else (if em == 0 then some 0 else none)
    | .m1 _ t1, .oneTau c =>
      if t1 < 0 && c < 0 then (if em == 2 then some 0 else if em == 0 then some (adj t1) else none)
      else (if em == 0 then some 0 else none)
    | _, _ =>
      if em == 0 then some 0 else none


set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- The metadata junction function agrees with the geometric edge mode and deducted cost. -/
theorem v10ExpectedEdge_of_classes {a b : ClassV9} {ma mb : V10NodeMeta}
    (hca : ma.EdgeCoherent) (hcb : mb.EdgeCoherent)
    (ha : a.flR = ma.flR.tag) (hb : b.flL = mb.flL.tag)
    (hn : ¬ (ma.isM1 = true ∧ mb.isM1 = true)) :
    v10ExpectedEdge ma mb (emV9 a b) =
      some (min 0 (wV9 a b + ma.rhoR + mb.rhoL)) := by
  classical
  obtain ⟨_, hfa, _, hma, _, _, _, hra⟩ := hca
  obtain ⟨hfb, _, hmb, _, _, _, hrb, _⟩ := hcb
  have hnm : (ma.isM1 && mb.isM1) = false := by
    cases h1 : ma.isM1 <;> cases h2 : mb.isM1 <;> simp_all
  unfold emV9 wV9
  rw [ha, hb]
  unfold v10ExpectedEdge
  rw [hnm]
  simp only [Bool.false_eq_true, ↓reduceIte]
  clear ha hb hnm
  cases hboola : a.m1R <;> cases hboolb : b.m1L <;>
    cases hmaF : ma.flR <;> cases hmbF : mb.flL <;>
    simp only [hmaF, hmbF, V10FlankMeta.tag, V10FlankMeta.Valid, FlankTagV9.isM1,
      FlankTagV9.mergeable, FlankTagV9.m1Cost, FlankTagV9.juncW,
      FlankTagV9.toBase, OuterClassifyBase.juncW, Bool.false_eq_true,
      Bool.true_eq_false, and_true, and_false,
      true_and, false_and, ↓reduceIte, add_sub_cancel_left] at hfa hfb hma hmb ⊢ <;>
    split_ifs <;> simp_all <;> omega

/-! ## Assignment construction with the bins already selected -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem v10ExpectedMeta_m1_and_reserves (i : Fin 510) :
    ((V10ExpectedMeta i).isM1 = true → (V10ExpectedMeta i).isSink = false) ∧
    reserveOf (V10ExpectedMeta i).flL.tag ≤ 336 ∧
    reserveOf (V10ExpectedMeta i).flR.tag ≤ 336 := by
  revert i
  decide

theorem V10RealizedRecord.isM1Edge {q : V10ClassRecord} (hq : V10RealizedRecord C r q)
    (hm : (V10ExpectedMeta q.cls.nodeId).isM1 = true) : IsM1Edge C r := by
  have hs := (v10ExpectedMeta_m1_and_reserves ⟨q.cls.nodeId, hq.agrees.hid⟩).1 hm
  have hs' : q.cls.isSink = false := hq.agrees.hsink.trans hs
  have hg := hq.ok.hgeom hs'
  have hm' : q.cls.geom.isM1 = true := by rw [hq.agrees.hgeom]; exact hm
  exact ⟨hg.hmatch.2.2.2.2.1 hm', (hg.hm1 hm').2.2⟩

theorem V10RealizedRecord.flank_m1 {q : V10ClassRecord} (hq : V10RealizedRecord C r q) :
    (q.cls.flL.isM1 = true → IsM1Edge C r) ∧
    (q.cls.flR.isM1 = true → IsM1Edge C r) := by
  obtain ⟨_, _, hl, hr, _⟩ := v10ExpectedMeta_edgeCoherent ⟨q.cls.nodeId, hq.agrees.hid⟩
  constructor
  · intro hm
    apply hq.isM1Edge
    rw [hq.agrees.hflL, hl] at hm
    exact hm
  · intro hm
    apply hq.isM1Edge
    rw [hq.agrees.hflR, hr] at hm
    exact hm

theorem V10RealizedRecord.reserves {q : V10ClassRecord} (hq : V10RealizedRecord C r q) :
    reserveOf q.cls.flL ≤ 336 ∧ reserveOf q.cls.flR ≤ 336 := by
  rw [hq.agrees.hflL, hq.agrees.hflR]
  exact (v10ExpectedMeta_m1_and_reserves ⟨q.cls.nodeId, hq.agrees.hid⟩).2

/-- Actual M1 edges have two non-M1 neighbors, including cyclic intervals of small size. -/
theorem m1_neighbors_nonM1 (h : IsM1Edge C r) :
    ¬ IsM1Edge C (cycPrev (numIntervals_pos C) r) ∧
    ¬ IsM1Edge C (cycNext (numIntervals_pos C) r) := by
  refine ⟨fun hp => ?_, fun hn => OuterMntiPentagon.not_adj_isM1Edge C r ⟨h, hn⟩⟩
  apply OuterMntiPentagon.not_adj_isM1Edge C (cycPrev (numIntervals_pos C) r)
  exact ⟨hp, by simpa only [cycNext_cycPrev] using h⟩

/-- Local allocations imply the global raw-supply obligation, with cyclic indices aligned. -/
theorem m1RawSupply_of_recordSupplies (recOf : Fin (numIntervals C) → V10ClassRecord)
    (hc : ∀ r, V10RealizedRecord C r (recOf r))
    (hs : ∀ r, IsM1Edge C r → M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
      (recOf (cycPrev (numIntervals_pos C) r)).cls
      (recOf (cycNext (numIntervals_pos C) r)).cls (recOf r)) :
    M1RawSupply C (fun r => (recOf r).cls) := by
  constructor
  · intro r hm _ hu
    have hp := hs (cycNext (numIntervals_pos C) r)
      ((hc _).flank_m1.1 hm)
    simpa only [cycPrev_cycNext] using hp.rawL hu
  · intro r _ hm _ hu
    exact (hs r ((hc r).flank_m1.2 hm)).rawR hu

/-- Two-pass completion: first-pass non-M1 records determine every M1 allocation.
The conclusion supplies raw M1 credits and actual-set reservation witnesses without
assuming either of them in the first-pass interface. -/
theorem exists_v10_two_pass
    (hbase : ∀ r, ¬ IsM1Edge C r → ∃ q : V10ClassRecord, V10RealizedRecord C r q) :
    ∃ recOf : Fin (numIntervals C) → V10ClassRecord,
      (∀ r, V10RealizedRecord C r (recOf r)) ∧
      M1RawSupply C (fun r => (recOf r).cls) ∧
      (∀ r, IsM1Edge C r → M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
        (recOf (cycPrev (numIntervals_pos C) r)).cls
        (recOf (cycNext (numIntervals_pos C) r)).cls (recOf r)) := by
  classical
  let base (r : Fin (numIntervals C)) : V10ClassRecord :=
    if hn : ¬ IsM1Edge C r then Classical.choose (hbase r hn)
    else m1ClassRecord .lo 0 0 false false
  have hbaseOK (r : Fin (numIntervals C)) (hn : ¬ IsM1Edge C r) :
      V10RealizedRecord C r (base r) := by
    simpa only [base, dite_eq_left hn] using Classical.choose_spec (hbase r hn)
  have hchoices (r : Fin (numIntervals C)) :
      ∃ q : V10ClassRecord, V10RealizedRecord C r q ∧
        (¬ IsM1Edge C r → q = base r) ∧
        (IsM1Edge C r → M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
          (base (cycPrev (numIntervals_pos C) r)).cls
          (base (cycNext (numIntervals_pos C) r)).cls q) := by
    by_cases hm : IsM1Edge C r
    · obtain ⟨hnL, hnR⟩ := m1_neighbors_nonM1 hm
      have hl := hbaseOK _ hnL
      have hr := hbaseOK _ hnR
      obtain ⟨q, hq, hs, _⟩ := exists_m1_class_record (cycNext_cycPrev _ r) hm
        _ _ hl.ok hr.ok hl.reserves.2 hr.reserves.1
      exact ⟨q, hq, fun hn => (hn hm).elim, fun _ => hs⟩
    · exact ⟨base r, hbaseOK r hm, fun _ => rfl, fun hh => (hm hh).elim⟩
  choose recOf hc he hs using hchoices
  have hs' (r : Fin (numIntervals C)) (hm : IsM1Edge C r) :
      M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
        (recOf (cycPrev (numIntervals_pos C) r)).cls
        (recOf (cycNext (numIntervals_pos C) r)).cls (recOf r) := by
    obtain ⟨hnL, hnR⟩ := m1_neighbors_nonM1 hm
    rw [he _ hnL, he _ hnR]
    exact hs r hm
  exact ⟨recOf, hc, m1RawSupply_of_recordSupplies recOf hc hs', hs'⟩

/-- Mode two carries a genuine reservation in the adjacent class's selectable set. -/
theorem emV9_two_reservation (recOf : Fin (numIntervals C) → V10ClassRecord)
    (hc : ∀ r, V10RealizedRecord C r (recOf r))
    (hs : ∀ r, IsM1Edge C r → M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
      (recOf (cycPrev (numIntervals_pos C) r)).cls
      (recOf (cycNext (numIntervals_pos C) r)).cls (recOf r))
    (r : Fin (numIntervals C))
    (he : emSeqV9 C (fun r => (recOf r).cls) r = 2) :
    (IsM1Edge C (cycNext (numIntervals_pos C) r) ∧
      ∃ sOpt : Option Plane,
        (∀ s, sOpt = some s → s ∈ (recOf r).cls.UR ∩
          cornerUpperL_gen C r (intLen C r - 3)) ∧
        (cornerUpperL_gen C r (intLen C r - 3) \
          (match sOpt with | none => ∅ | some s => {s})).card ≤ 1) ∨
    (IsM1Edge C r ∧
      ∃ sOpt : Option Plane,
        (∀ s, sOpt = some s → s ∈ (recOf (cycNext (numIntervals_pos C) r)).cls.UL ∩
          cornerUpperR_gen C r) ∧
        (cornerUpperR_gen C r \
          (match sOpt with | none => ∅ | some s => {s})).card ≤ 1) := by
  classical
  change emV9 (recOf r).cls (recOf (cycNext (numIntervals_pos C) r)).cls = 2 at he
  by_cases hB : (recOf (cycNext (numIntervals_pos C) r)).cls.flL.isM1 = true
  · simp only [emV9, ite_eq_left hB] at he
    have hcost : FlankTagV9.m1Cost (recOf r).cls.flR
        (recOf (cycNext (numIntervals_pos C) r)).cls.flL < 0 ∧
        (recOf (cycNext (numIntervals_pos C) r)).cls.m1L = false := by
      by_contra hn
      simp only [ite_eq_right hn] at he
      omega
    have hm := (hc _).flank_m1.1 hB
    have hp := hs _ hm
    rw [cycPrev_cycNext] at hp
    exact Or.inl ⟨hm, m1BrokenAt_ext_le_one (hp.brokenL hcost.2 hcost.1)⟩
  · by_cases hA : (recOf r).cls.flR.isM1 = true
    · simp only [emV9, ite_eq_right hB, ite_eq_left hA] at he
      have hcost : FlankTagV9.m1Cost (recOf (cycNext (numIntervals_pos C) r)).cls.flL
          (recOf r).cls.flR < 0 ∧ (recOf r).cls.m1R = false := by
        by_contra hn
        simp only [ite_eq_right hn] at he
        omega
      have hm := (hc _).flank_m1.2 hA
      exact Or.inr ⟨hm, m1BrokenAt_ext_le_one ((hs _ hm).brokenR hcost.2 hcost.1)⟩
    · simp only [emV9, ite_eq_right hB, ite_eq_right hA] at he
      split_ifs at he; omega

/-- Abstract certificate tables agree with the independent metadata on valid identifiers. -/
structure V10TablesAgree (W_node : ℕ → ℤ) (rightAnc leftAnc : ℕ → ℕ)
    (nodeGeom : ℕ → GeomBlockSpec) (isSink : ℕ → Bool) : Prop where
  hW : ∀ i < 510, W_node i = (V10ExpectedMeta i).W_lo - (V10ExpectedMeta i).hiT_delta
  hRA : ∀ i < 510, rightAnc i = (V10ExpectedMeta i).rightAnc
  hLA : ∀ i < 510, leftAnc i = (V10ExpectedMeta i).leftAnc
  hgeom : ∀ i < 510, nodeGeom i = (V10ExpectedMeta i).geom
  hsink : ∀ i < 510, isSink i = (V10ExpectedMeta i).isSink

theorem V10RecordAgrees.specAgrees {q : V10ClassRecord}
    (h : V10RecordAgrees q) {W_node : ℕ → ℤ} {rightAnc leftAnc : ℕ → ℕ}
    {nodeGeom : ℕ → GeomBlockSpec} {isSink : ℕ → Bool}
    (ht : V10TablesAgree W_node rightAnc leftAnc nodeGeom isSink) :
    SpecAgreesV9 W_node rightAnc leftAnc nodeGeom isSink q.cls := by
  refine ⟨by have := h.hid; omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht.hW _ h.hid, h.hW, h.hΔ]
  · exact (ht.hRA _ h.hid).trans h.hRA.symm
  · exact (ht.hLA _ h.hid).trans h.hLA.symm
  · exact (ht.hgeom _ h.hid).trans h.hgeom.symm
  · exact (ht.hsink _ h.hid).trans h.hsink.symm

/-- This constructor preserves the actual selected bin, including the 505/509 split.
Geometric classification and M1 allocation are explicit inputs to this assembly step. -/
noncomputable def v10AssignmentOfRecords
    (recOf : Fin (numIntervals C) → V10ClassRecord)
    (W_node : ℕ → ℤ) (rightAnc leftAnc : ℕ → ℕ)
    (nodeGeom : ℕ → GeomBlockSpec) (isSink : ℕ → Bool)
    (ht : V10TablesAgree W_node rightAnc leftAnc nodeGeom isSink)
    (hRlt : ∀ n, rightAnc n < 4)
    (hm : ∀ r, V10RecordAgrees (recOf r))
    (hc : ∀ r, ClassV9OK C r (recOf r).cls)
    (hb : ∀ r, FlankBinOK (recOf r).cls.Δ (recOf r).bLo (recOf r).bHi (recOf r).cls.slL)
    (hM1 : M1RawSupply C (fun r => (recOf r).cls)) : OuterAssignment M C :=
  mkOuterAssignment_of_flankBins C (fun r => (recOf r).cls.nodeId)
    (emSeqV9 C (fun r => (recOf r).cls)) rightAnc leftAnc W_node
    (fun r => (recOf r).cls.W_lo) (wOrigV9 C (fun r => (recOf r).cls))
    (fun r => (recOf r).cls.Δ) (fun r => (recOf r).bLo) (fun r => (recOf r).bHi)
    (fun r => (recOf r).cls.slL) (fun r => (recOf r).cls.slR)
    (fun r => by have := (hm r).hid; omega)
    (fun r => emSeqV9_lt_four C (fun r => (recOf r).cls) r) hRlt
    (fun r => by rw [(hm r).specAgrees ht |>.hW]; exact (hc r).hW_lo)
    (fun r => by rw [(hm r).specAgrees ht |>.hW]; exact (hc r).hW_hi)
    (fun r => (hm r).specAgrees ht |>.hW)
    (fun r => (hc r).hzone.hL0) (fun r => (hc r).hzone.hR0)
    (fun r => (hc r).hΔ) (fun r => (hc r).hzone.hzone) (fun r => (hc r).hhiT) hb
    (hedge0_of_classV9 (fun r => (recOf r).cls) hc hM1.1 hM1.2)

/-- Exact fields of the assignment assembled from fixed bins. -/
theorem v10AssignmentOfRecords_spec
    (recOf : Fin (numIntervals C) → V10ClassRecord)
    (W_node : ℕ → ℤ) (rightAnc leftAnc : ℕ → ℕ)
    (nodeGeom : ℕ → GeomBlockSpec) (isSink : ℕ → Bool)
    (ht : V10TablesAgree W_node rightAnc leftAnc nodeGeom isSink)
    (hRlt : ∀ n, rightAnc n < 4)
    (hm : ∀ r, V10RecordAgrees (recOf r))
    (hc : ∀ r, ClassV9OK C r (recOf r).cls)
    (hb : ∀ r, FlankBinOK (recOf r).cls.Δ (recOf r).bLo (recOf r).bHi (recOf r).cls.slL)
    (hM1 : M1RawSupply C (fun r => (recOf r).cls)) :
    let A := v10AssignmentOfRecords recOf W_node rightAnc leftAnc nodeGeom isSink ht hRlt hm hc hb hM1
    A.I = (fun r => (recOf r).cls.nodeId) ∧
    A.emSeq = emSeqV9 C (fun r => (recOf r).cls) ∧
    A.rightAnc = rightAnc ∧ A.leftAnc = leftAnc ∧ A.W_node = W_node ∧
    (∀ r, A.w_e r = min 0 (wOrigV9 C (fun r => (recOf r).cls) r +
      ((recOf r).cls.Δ - (recOf r).bLo) +
      (recOf (cycNext (numIntervals_pos C) r)).bHi)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- Sink-free occurrences obtain geometric windows from the same records and tables. -/
theorem ruleWindowGeom_of_v10_records
    (recOf : Fin (numIntervals C) → V10ClassRecord)
    (W_node : ℕ → ℤ) (rightAnc leftAnc : ℕ → ℕ)
    (nodeGeom : ℕ → GeomBlockSpec) (isSink : ℕ → Bool)
    (ht : V10TablesAgree W_node rightAnc leftAnc nodeGeom isSink)
    (hm : ∀ r, V10RecordAgrees (recOf r))
    (hc : ∀ r, ClassV9OK C r (recOf r).cls)
    {rEnd : Fin (numIntervals C)} {rule : RuleSpec}
    (hocc : RuleOccursEndingAt (numIntervals_pos C) (fun r => (recOf r).cls.nodeId)
      (emSeqV9 C (fun r => (recOf r).cls)) rightAnc leftAnc rEnd rule)
    (hla : rule.la ≤ 1) (hra : rule.ra ≤ 1)
    (hnosink : ∀ n ∈ rule.nodes, isSink n = false) :
    RuleWindowGeom C nodeGeom
      (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd) rule ∧
    (rule.la = 1 →
      (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C
        (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd))))).card ≤ 4) ∧
    (rule.ra = 1 →
      (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C)
        (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd)
        rule.nodes.length))))).card ≤ 4) :=
  ruleWindowGeom_of_v9_class C (fun r => (recOf r).cls) rightAnc leftAnc W_node nodeGeom isSink
    hc (fun r => (hm r).specAgrees ht) hocc hla hra hnosink

/-- Completeness contract for an abstract outgoing edge table. -/
def V10LegalOutComplete (legalOut : ℕ → List BaseEdge) : Prop :=
  ∀ i < 510, ∀ j < 510, ∀ em we,
    v10ExpectedEdge (V10ExpectedMeta i) (V10ExpectedMeta j) em = some we →
      ∃ e ∈ legalOut i, e.j = j ∧ e.em = em ∧ e.we = we

/-- The adjacency ban is geometric, including M1 sink nodes. -/
theorem v10_records_no_adj_M1
    (recOf : Fin (numIntervals C) → V10ClassRecord)
    (hgeom : ∀ r, (V10ExpectedMeta (recOf r).cls.nodeId).isM1 = true → IsM1Edge C r)
    (r : Fin (numIntervals C)) :
    ¬ ((V10ExpectedMeta (recOf r).cls.nodeId).isM1 = true ∧
      (V10ExpectedMeta (recOf (cycNext (numIntervals_pos C) r)).cls.nodeId).isM1 = true) := by
  rintro ⟨ha, hb⟩
  exact OuterMntiPentagon.not_adj_isM1Edge C r ⟨hgeom r ha, hgeom _ hb⟩

/-- Legal edges carry exactly the selected-bin deduction, including the split node. -/
theorem legalEdge_of_v10_records
    (recOf : Fin (numIntervals C) → V10ClassRecord)
    (hm : ∀ r, V10RecordAgrees (recOf r))
    (hgeom : ∀ r, (V10ExpectedMeta (recOf r).cls.nodeId).isM1 = true → IsM1Edge C r)
    (legalOut : ℕ → List BaseEdge) (hcomplete : V10LegalOutComplete legalOut)
    (r : Fin (numIntervals C)) :
    ∃ e ∈ legalOut (recOf r).cls.nodeId,
      e.j = (recOf (cycNext (numIntervals_pos C) r)).cls.nodeId ∧
      e.em = emSeqV9 C (fun i => (recOf i).cls) r ∧
      e.we = min 0 (wOrigV9 C (fun i => (recOf i).cls) r +
        ((recOf r).cls.Δ - (recOf r).bLo) +
        (recOf (cycNext (numIntervals_pos C) r)).bHi) := by
  have hca := v10ExpectedMeta_edgeCoherent ⟨(recOf r).cls.nodeId, (hm r).hid⟩
  have hcb := v10ExpectedMeta_edgeCoherent
    ⟨(recOf (cycNext (numIntervals_pos C) r)).cls.nodeId, (hm _).hid⟩
  have he := v10ExpectedEdge_of_classes hca hcb (hm r).hflR (hm _).hflL
    (v10_records_no_adj_M1 recOf hgeom r)
  have hra := hca.2.2.2.2.2.1
  have hlb := hcb.2.2.2.2.1
  rw [hra, hlb, ← (hm r).hΔ, ← (hm r).hbLo, ← (hm _).hbHi] at he
  exact hcomplete _ (hm r).hid _ (hm _).hid _ _ he

/-- Assembly after geometric classification and M1 allocation, with exact legal edge
weights and all sink-free window obligations. This theorem does not assert that those
classification and allocation inputs have already been constructed. -/
theorem v10_assignment_of_classified_records
    (recOf : Fin (numIntervals C) → V10ClassRecord)
    (W_node : ℕ → ℤ) (rightAnc leftAnc : ℕ → ℕ)
    (nodeGeom : ℕ → GeomBlockSpec) (isSink : ℕ → Bool)
    (ht : V10TablesAgree W_node rightAnc leftAnc nodeGeom isSink)
    (hRlt : ∀ n, rightAnc n < 4)
    (hm : ∀ r, V10RecordAgrees (recOf r))
    (hc : ∀ r, ClassV9OK C r (recOf r).cls)
    (hb : ∀ r, FlankBinOK (recOf r).cls.Δ (recOf r).bLo (recOf r).bHi (recOf r).cls.slL)
    (hM1 : M1RawSupply C (fun r => (recOf r).cls))
    (hgeom : ∀ r, (V10ExpectedMeta (recOf r).cls.nodeId).isM1 = true → IsM1Edge C r)
    (legalOut : ℕ → List BaseEdge) (hcomplete : V10LegalOutComplete legalOut) :
    ∃ A : OuterAssignment M C,
      A.I = (fun r => (recOf r).cls.nodeId) ∧
      A.emSeq = emSeqV9 C (fun r => (recOf r).cls) ∧
      A.rightAnc = rightAnc ∧ A.leftAnc = leftAnc ∧ A.W_node = W_node ∧
      (∀ r, ∃ e ∈ legalOut (A.I r),
        e.j = A.I (cycNext (numIntervals_pos C) r) ∧ e.em = A.emSeq r ∧ e.we = A.w_e r) ∧
      (∀ (rEnd : Fin (numIntervals C)) (rule : RuleSpec),
        RuleOccursEndingAt (numIntervals_pos C) A.I A.emSeq rightAnc leftAnc rEnd rule →
        rule.la ≤ 1 → rule.ra ≤ 1 → (∀ n ∈ rule.nodes, isSink n = false) →
        RuleWindowGeom C nodeGeom
          (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd) rule ∧
        (rule.la = 1 →
          (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C
            (Nat.iterate (cycPrev (numIntervals_pos C))
              (rule.nodes.length - 1) rEnd))))).card ≤ 4) ∧
        (rule.ra = 1 →
          (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C)
            (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd)
            rule.nodes.length))))).card ≤ 4)) := by
  let A := v10AssignmentOfRecords recOf W_node rightAnc leftAnc nodeGeom isSink
    ht hRlt hm hc hb hM1
  refine ⟨A, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro r
    exact legalEdge_of_v10_records recOf hm hgeom legalOut hcomplete r
  · intro rEnd rule hocc hla hra hnosink
    exact ruleWindowGeom_of_v10_records recOf W_node rightAnc leftAnc nodeGeom isSink
      ht hm hc hocc hla hra hnosink

/-- Certificate-independent assignment assembly once the non-M1 first pass is supplied.
All M1 allocation, broken reservations, and edge inequalities are proved by the second pass. -/
theorem exists_v10_outerAssignment_of_nonM1
    (hbase : ∀ r, ¬ IsM1Edge C r → ∃ q : V10ClassRecord, V10RealizedRecord C r q)
    (W_node : ℕ → ℤ) (rightAnc leftAnc : ℕ → ℕ)
    (nodeGeom : ℕ → GeomBlockSpec) (isSink : ℕ → Bool)
    (ht : V10TablesAgree W_node rightAnc leftAnc nodeGeom isSink)
    (hRlt : ∀ n, rightAnc n < 4)
    (legalOut : ℕ → List BaseEdge) (hcomplete : V10LegalOutComplete legalOut) :
    ∃ recOf : Fin (numIntervals C) → V10ClassRecord,
      (∀ r, V10RealizedRecord C r (recOf r)) ∧
      M1RawSupply C (fun r => (recOf r).cls) ∧
      (∀ r, IsM1Edge C r → M1RecordSupply C (cycPrev (numIntervals_pos C) r) r
        (recOf (cycPrev (numIntervals_pos C) r)).cls
        (recOf (cycNext (numIntervals_pos C) r)).cls (recOf r)) ∧
    ∃ A : OuterAssignment M C,
      A.I = (fun r => (recOf r).cls.nodeId) ∧
      A.emSeq = emSeqV9 C (fun r => (recOf r).cls) ∧
      A.rightAnc = rightAnc ∧ A.leftAnc = leftAnc ∧ A.W_node = W_node ∧
      (∀ r, ∃ e ∈ legalOut (A.I r),
        e.j = A.I (cycNext (numIntervals_pos C) r) ∧ e.em = A.emSeq r ∧ e.we = A.w_e r) ∧
      (∀ (rEnd : Fin (numIntervals C)) (rule : RuleSpec),
        RuleOccursEndingAt (numIntervals_pos C) A.I A.emSeq rightAnc leftAnc rEnd rule →
        rule.la ≤ 1 → rule.ra ≤ 1 → (∀ n ∈ rule.nodes, isSink n = false) →
        RuleWindowGeom C nodeGeom
          (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd) rule ∧
        (rule.la = 1 →
          (unitNbs M.X (C.poly.v (C.poly.prev (deg3Idx C
            (Nat.iterate (cycPrev (numIntervals_pos C))
              (rule.nodes.length - 1) rEnd))))).card ≤ 4) ∧
        (rule.ra = 1 →
          (unitNbs M.X (C.poly.v (C.poly.next (deg3Idx C (cycShift (numIntervals_pos C)
            (Nat.iterate (cycPrev (numIntervals_pos C)) (rule.nodes.length - 1) rEnd)
            rule.nodes.length))))).card ≤ 4)) := by
  obtain ⟨recOf, hc, hM1, hs⟩ := exists_v10_two_pass hbase
  refine ⟨recOf, hc, hM1, hs, ?_⟩
  exact v10_assignment_of_classified_records recOf W_node rightAnc leftAnc nodeGeom isSink
    ht hRlt (fun r => (hc r).agrees) (fun r => (hc r).ok) (fun r => (hc r).bin) hM1
    (fun r hm => (hc r).isM1Edge hm) legalOut hcomplete

/-! ## Section A: Impossible length-two intervals, universal hi-T lift engine, sinks, and `triD1` -/

/-- No boundary interval has length two: the two degree-three endpoints cannot be
connected by a unit chord (`outer_no_chord_of_ccw_sum_le_one`), so together they form a
two-vertex independent set with at most five open neighbors, contradicting `M.hmin_openNb`. -/
theorem intLen_ne_two (C : OuterBoundary M.X) (r : Fin (numIntervals C)) :
    intLen C r ≠ 2 := by
  classical
  intro h2
  have h6 : 6 ≤ C.poly.verts.length := by
    have h := M.has_six_outer_deg3 C
    have hle : (Finset.univ.filter (fun i : Fin C.poly.verts.length =>
        (unitNbs M.X (C.poly.v i)).card = 3)).card ≤
        (Finset.univ : Finset (Fin C.poly.verts.length)).card := Finset.card_le_univ _
    simpa only [Finset.card_fin] using h.trans hle
  set a := deg3Idx C r
  set p1Idx := intVert C r 1
  set b := intVert C r 2
  have hb_last : b = deg3Idx C (cycNext (numIntervals_pos C) r) := by
    change intVert C r 2 = _
    rw [← h2, intVert_last]
  have hb_shift : b = shiftVert C a 2 := rfl
  have hp1_shift : p1Idx = shiftVert C a 1 := rfl
  have hp1_next : p1Idx = C.poly.next a := by
    have := intVert_next C r 0
    rwa [intVert_zero] at this
  have hb_next : b = C.poly.next p1Idx := by
    exact (intVert_next C r 1).symm
  have hab_idx : a ≠ b := by
    intro h
    have hval := congrArg Fin.val h
    have haLt := a.isLt
    change a.val = (a.val + 2) % C.poly.verts.length at hval
    have hmod : (a.val + 2) % C.poly.verts.length =
        if a.val + 2 < C.poly.verts.length then a.val + 2
        else a.val + 2 - C.poly.verts.length := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at hval
    split_ifs at hval <;> omega
  have hab : C.poly.v a ≠ C.poly.v b := fun h => hab_idx (C.poly.v_inj h)
  have hnc : dist (C.poly.v a) (C.poly.v b) ≠ 1 := by
    rw [hb_shift]
    apply outer_no_chord_of_ccw_sum_le_one M.hX C a (L := 2) (by omega) (by omega)
    have hioo : Finset.Ioo 0 2 = ({1} : Finset ℕ) := by decide
    rw [hioo, Finset.sum_singleton]
    have hd4 : 4 ≤ (unitNbs M.X (C.poly.v (shiftVert C a 1))).card :=
      intVert_interior_deg_ge_four C r (j := 1) (by omega) (by omega)
    omega
  set T : Finset Plane := {C.poly.v a, C.poly.v b}
  have hTsub : T ⊆ M.X := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact C.mem_X _
  have hTne : T.Nonempty := Finset.insert_nonempty _ _
  have hTind : IsIndepPlane T := by
    intro x hx y hy hxy
    simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hnc
    · rwa [dist_comm]
    · exact absurd rfl hxy
  have hTcard : T.card = 2 := Finset.card_pair hab
  have hNsub : openNbPlane M.X T ⊆ unitNbs M.X (C.poly.v a) ∪ unitNbs M.X (C.poly.v b) := by
    intro z hz
    obtain ⟨hzX, _, w, hwT, hdw⟩ := Finset.mem_filter.mp hz
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hwT
    rcases hwT with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzX, hdw⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzX, hdw⟩)
  have hp1_a : C.poly.v p1Idx ∈ unitNbs M.X (C.poly.v a) :=
    Finset.mem_filter.mpr ⟨C.mem_X _, by rw [hp1_next]; exact C.edge_dist_one a⟩
  have hp1_b : C.poly.v p1Idx ∈ unitNbs M.X (C.poly.v b) :=
    Finset.mem_filter.mpr ⟨C.mem_X _, by rw [hb_next, dist_comm]; exact C.edge_dist_one p1Idx⟩
  have hinter : 1 ≤ (unitNbs M.X (C.poly.v a) ∩ unitNbs M.X (C.poly.v b)).card :=
    Finset.card_pos.mpr ⟨C.poly.v p1Idx, Finset.mem_inter.mpr ⟨hp1_a, hp1_b⟩⟩
  have hda : (unitNbs M.X (C.poly.v a)).card = 3 := deg3Idx_deg C r
  have hdb : (unitNbs M.X (C.poly.v b)).card = 3 := by rw [hb_last]; exact deg3Idx_deg C _
  have hunion := Finset.card_union_add_card_inter (unitNbs M.X (C.poly.v a))
    (unitNbs M.X (C.poly.v b))
  have hNcard : (openNbPlane M.X T).card ≤ 5 := by
    have hle := Finset.card_le_card hNsub
    omega
  have hmin := M.hmin_openNb T hTsub hTne hTind
  rw [hTcard] at hmin
  omega

/-- Every non-M1 interval that is not a one-edge triangle has length at least three. -/
theorem three_le_intLen_of_not_m1_not_tri1 (hm : ¬ IsM1Edge C r)
    (hnt : ¬ (intLen C r = 1 ∧ isTriEdge M.X C (deg3Idx C r))) :
    3 ≤ intLen C r := by
  have hpos := intLen_pos C r
  have h2 := intLen_ne_two C r
  by_contra hlt
  have h1 : intLen C r = 1 := by omega
  by_cases ht : isTriEdge M.X C (deg3Idx C r)
  · exact hnt ⟨h1, ht⟩
  · exact hm ⟨h1, ht⟩

/-- Upper effective-turn cap for non-sink lifts of a canonical node. -/
def v10CanonCap (cid : ℕ) : ℤ :=
  let m := V10ExpectedMeta cid
  if m.leftAnc == 1 && m.rightAnc == 1 then 1200 else 1500

/-- Non-adjacent lift transitions in `v10ExpectedRows` (pointing into `364..508`). -/
def v10NextLiftJumps : List (ℕ × ℕ) := [
  (2, 370), (5, 371), (8, 372), (11, 373), (14, 374), (16, 375), (18, 376), (20, 377), (23, 378), (25, 379),
  (27, 380), (30, 381), (32, 382), (34, 383), (36, 384), (38, 385), (40, 386), (42, 387), (44, 388), (46, 389),
  (48, 390), (50, 391), (52, 392), (54, 393), (57, 394), (59, 395), (61, 396), (64, 397), (66, 398), (68, 399),
  (70, 400), (72, 401), (74, 402), (76, 403), (78, 404), (80, 405), (82, 406), (84, 407), (86, 408), (88, 409),
  (90, 410), (92, 411), (94, 412), (254, 413), (255, 414), (256, 415), (257, 416), (258, 417), (259, 418), (260, 419),
  (261, 420), (262, 421), (263, 422), (264, 364), (265, 423), (266, 424), (267, 425), (268, 426), (269, 427), (270, 428),
  (271, 429), (272, 365), (273, 430), (274, 431), (275, 432), (276, 433), (277, 434), (278, 435), (279, 436), (280, 437),
  (281, 438), (282, 439), (283, 440), (284, 441), (285, 442), (286, 443), (287, 444), (288, 445), (289, 446), (290, 447),
  (291, 448), (292, 449), (293, 450), (294, 451), (295, 452), (296, 453), (297, 454), (298, 455), (299, 456), (300, 457),
  (301, 458), (302, 459), (303, 460), (304, 461), (305, 462), (306, 463), (308, 464), (310, 465), (311, 466), (312, 467),
  (313, 468), (314, 469), (315, 366), (316, 470), (317, 471), (318, 472), (319, 473), (320, 367), (321, 474), (322, 475),
  (323, 476), (324, 477), (325, 368), (326, 478), (327, 479), (328, 480), (329, 481), (330, 482), (331, 483), (332, 369),
  (333, 484), (334, 485), (335, 486), (336, 487), (337, 488), (338, 489), (339, 490), (340, 491), (341, 492), (342, 493),
  (343, 494), (344, 495), (345, 496), (346, 497), (347, 498), (348, 499), (349, 500), (350, 501), (351, 502), (364, 503),
  (365, 504), (366, 505), (367, 506), (368, 507), (369, 508)
]

def v10NextLift (i : ℕ) : ℕ :=
  match v10NextLiftJumps.find? (fun p => p.1 == i) with
  | some p => p.2
  | none => i + 1

/-- Validity predicate for a non-M1, non-sink canonical node identifier. -/
def V10CanonSpec (cid : ℕ) : Prop :=
  cid < 364 ∧ (V10ExpectedMeta cid).canonId = cid ∧
    (V10ExpectedMeta cid).isM1 = false ∧ (V10ExpectedMeta cid).isSink = false ∧
    (V10ExpectedMeta cid).teLo = 600 - (V10ExpectedMeta cid).W_lo

instance (cid : ℕ) : Decidable (V10CanonSpec cid) := by
  unfold V10CanonSpec; infer_instance

/-- Row-level lift coherence across all `i < 509` non-M1 non-sink rows. -/
def V10LiftRowOK (i : Fin 509) : Prop :=
  let m := V10ExpectedMeta i
  (m.isM1 = false ∧ m.isSink = false) →
    let c := V10ExpectedMeta m.canonId
    m.canonId < 364 ∧
    m.W_lo = c.W_lo ∧ m.flL = c.flL ∧ m.flR = c.flR ∧
    m.leftAnc = c.leftAnc ∧ m.rightAnc = c.rightAnc ∧
    m.dMin = c.dMin ∧ m.t0 = c.t0 ∧ m.tL = c.tL ∧ m.hasT = c.hasT ∧
    1 ≤ m.dMin ∧
    m.teLo = 600 - m.W_lo + m.hiT_delta ∧
    m.teLo < m.teHi ∧
    m.teHi ≤ v10CanonCap m.canonId ∧
    m.teHi ≤ 1500 ∧
    (if i.val = 505 then m.hiT_delta = 300 ∧ m.bLo = 0 ∧ m.bHi = 150
     else m.bLo = 0 ∧ m.bHi = m.hiT_delta) ∧
    (m.teHi < v10CanonCap m.canonId →
      let j := v10NextLift i.val
      let q := V10ExpectedMeta j
      j < 509 ∧ q.canonId = m.canonId ∧ q.isM1 = false ∧ q.isSink = false ∧ q.teLo = m.teHi)

instance (i : Fin 509) : Decidable (V10LiftRowOK i) := by
  unfold V10LiftRowOK; infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem v10_lift_meta_ok (i : Fin 509) : V10LiftRowOK i := by
  revert i; decide

set_option maxRecDepth 4000 in
theorem v10_505_509_meta :
    let m5 := V10ExpectedMeta 505
    let m9 := V10ExpectedMeta 509
    m9.canonId = m5.canonId ∧ m9.W_lo = m5.W_lo ∧ m9.hiT_delta = m5.hiT_delta ∧
    m9.flL = m5.flL ∧ m9.flR = m5.flR ∧ m9.leftAnc = m5.leftAnc ∧ m9.rightAnc = m5.rightAnc ∧
    m9.isM1 = m5.isM1 ∧ m9.isSink = m5.isSink ∧ m9.geom = m5.geom ∧
    m9.bLo = 150 ∧ m9.bHi = 300 := by
  decide

/-- Every `te` in the canonical `[teLo, cap)` range lands in a non-M1 non-sink lift row `j < 509`. -/
theorem v10_exists_lift_row {cid : ℕ} (hcid : V10CanonSpec cid) {te : ℝ}
    (hlo : ((V10ExpectedMeta cid).teLo : ℝ) * ddeg ≤ te)
    (hhi : te < ((v10CanonCap cid : ℤ) : ℝ) * ddeg) :
    ∃ j : Fin 509, (V10ExpectedMeta j).canonId = cid ∧
      (V10ExpectedMeta j).isM1 = false ∧ (V10ExpectedMeta j).isSink = false ∧
      ((V10ExpectedMeta j).teLo : ℝ) * ddeg ≤ te ∧
      te ≤ ((V10ExpectedMeta j).teHi : ℝ) * ddeg := by
  classical
  let S : Finset (Fin 509) := Finset.univ.filter fun j =>
    (V10ExpectedMeta j).canonId = cid ∧
    (V10ExpectedMeta j).isM1 = false ∧
    (V10ExpectedMeta j).isSink = false ∧
    ((V10ExpectedMeta j).teLo : ℝ) * ddeg ≤ te
  have hcid_lt : cid < 509 := by have := hcid.1; omega
  have hmem0 : (⟨cid, hcid_lt⟩ : Fin 509) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcid.2.1, hcid.2.2.1, hcid.2.2.2.1, hlo⟩
  obtain ⟨j, hjS, hmax⟩ := S.exists_max_image (fun k : Fin 509 => (V10ExpectedMeta k).teHi) ⟨_, hmem0⟩
  obtain ⟨_, hjc, hjm1, hjsink, hjlo⟩ := Finset.mem_filter.mp hjS
  refine ⟨j, hjc, hjm1, hjsink, hjlo, ?_⟩
  by_contra hgt
  have hjhi_lt : ((V10ExpectedMeta j).teHi : ℝ) * ddeg < te := not_le.mp hgt
  have hrow := v10_lift_meta_ok j ⟨hjm1, hjsink⟩
  have hcap_lt : (V10ExpectedMeta j).teHi < v10CanonCap (V10ExpectedMeta j).canonId := by
    rw [hjc]
    have hltR : ((V10ExpectedMeta j).teHi : ℝ) * ddeg < ((v10CanonCap cid : ℤ) : ℝ) * ddeg :=
      lt_trans hjhi_lt hhi
    have hltR' : ((V10ExpectedMeta j).teHi : ℝ) < ((v10CanonCap cid : ℤ) : ℝ) :=
      lt_of_mul_lt_mul_right hltR ddeg_pos.le
    exact_mod_cast hltR'
  obtain ⟨hk_lt, hkc, hkm1, hksink, hklo⟩ := hrow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hcap_lt
  let k : Fin 509 := ⟨v10NextLift j.val, hk_lt⟩
  have hkS : k ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hkm1, hksink, ?_⟩
    · rw [hkc, hjc]
    · change ((V10ExpectedMeta (v10NextLift j.val)).teLo : ℝ) * ddeg ≤ te
      rw [hklo]
      exact hjhi_lt.le
  have hk_row := v10_lift_meta_ok k ⟨hkm1, hksink⟩
  have hk_inc : (V10ExpectedMeta j).teHi < (V10ExpectedMeta k).teHi := by
    have := hk_row.2.2.2.2.2.2.2.2.2.2.2.2.1
    change (V10ExpectedMeta (v10NextLift j.val)).teLo < (V10ExpectedMeta k).teHi at this
    omega
  have hle := hmax k hkS
  omega

set_option maxRecDepth 4000 in
/-- Universal hi-T lift realization: any non-M1 non-sink canonical certificate lifts cleanly to an
exact realized `V10ClassRecord` (including the 505/509 allocation split for canon 315) with
`v10DPCanon q.cls.nodeId = cid`. -/
theorem realize_of_canon {cid : ℕ} (hcid : V10CanonSpec cid)
    {sL sR : ℝ} {V U : Finset Plane}
    (hcert : V9Cert C r (V10ExpectedMeta cid).W_lo
      (V10ExpectedMeta cid).flL.tag (V10ExpectedMeta cid).flR.tag sL sR V U)
    (hcap : intTEff C r < ((v10CanonCap cid : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false (V10ExpectedMeta cid).t0 (V10ExpectedMeta cid).tL)
    (hdmin : (V10ExpectedMeta cid).dMin ≤ intLen C r)
    (hLA : (V10ExpectedMeta cid).leftAnc = 1 → LeftAnchorOK C r)
    (hRA : (V10ExpectedMeta cid).rightAnc = 1 → RightAnchorOK C r) :
    ∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ v10DPCanon q.cls.nodeId = cid := by
  have hlo0 : ((V10ExpectedMeta cid).teLo : ℝ) * ddeg ≤ intTEff C r := by
    rw [hcid.2.2.2.2]
    exact hcert.hzone.intTEff_ge
  obtain ⟨j, hjc, hjm1, hjsink, hjlo, hjhi⟩ := v10_exists_lift_row hcid hlo0 hcap
  have hrow := v10_lift_meta_ok j ⟨hjm1, hjsink⟩
  have hbd := v10ExpectedMeta_bounds ⟨j.val, by omega⟩
  set m := V10ExpectedMeta j
  have hW : m.W_lo = (V10ExpectedMeta cid).W_lo := by rw [← hjc]; exact hrow.2.1
  have hflL : m.flL = (V10ExpectedMeta cid).flL := by rw [← hjc]; exact hrow.2.2.1
  have hflR : m.flR = (V10ExpectedMeta cid).flR := by rw [← hjc]; exact hrow.2.2.2.1
  have hLAeq : m.leftAnc = (V10ExpectedMeta cid).leftAnc := by rw [← hjc]; exact hrow.2.2.2.2.1
  have hRAeq : m.rightAnc = (V10ExpectedMeta cid).rightAnc := by rw [← hjc]; exact hrow.2.2.2.2.2.1
  have hdMin_eq : m.dMin = (V10ExpectedMeta cid).dMin := by rw [← hjc]; exact hrow.2.2.2.2.2.2.1
  have ht0_eq : m.t0 = (V10ExpectedMeta cid).t0 := by rw [← hjc]; exact hrow.2.2.2.2.2.2.2.1
  have htL_eq : m.tL = (V10ExpectedMeta cid).tL := by rw [← hjc]; exact hrow.2.2.2.2.2.2.2.2.1
  have hcert' : V9Cert C r m.W_lo m.flL.tag m.flR.tag sL sR V U := by
    rwa [hW, hflL, hflR]
  have hΔ0 : 0 ≤ m.hiT_delta := hbd.2.2.2.1
  have hT_ge : ((600 - m.W_lo + m.hiT_delta : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
    rwa [← hrow.2.2.2.2.2.2.2.2.2.2.2.1]
  have hgeom : IntervalNodeOK C m.geom r := by
    apply intervalNodeOK_of_flags_cap m.geom
    · change IntervalFlags C r m.isM1 m.t0 m.tL
      rwa [hjm1, ht0_eq, htL_eq]
    · rfl
    · exact hrow.2.2.2.2.2.2.2.2.2.2.1
    · change m.dMin ≤ intLen C r; rw [hdMin_eq]; exact hdmin
    · exact hjlo
    · exact hjhi
    · intro _; exact hrow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let cls : ClassV9 := mkClassV9 j.val m.W_lo m.hiT_delta [(0, m.hiT_delta)]
    m.flL.tag m.flR.tag sL sR V U false false false m.leftAnc m.rightAnc m.geom
  have hclsOK : ClassV9OK C r cls :=
    hcert'.classOK hΔ0 (realBinsCover_single hΔ0) hT_ge
      hbd.2.2.2.2.2.2.2.1 hbd.2.2.2.2.2.2.2.2 (fun _ => hgeom)
      (fun h => hLA (hLAeq ▸ h)) (fun h => hRA (hRAeq ▸ h))
  by_cases h505 : j.val = 505
  · have hsp := hrow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [h505, ↓reduceIte] at hsp
    have hΔ300 : cls.Δ = 300 := hsp.1
    refine ⟨flankSplitRecord cls, ⟨flankSplitRecord_classOK hclsOK, ?_,
      flankSplitRecord_bin hΔ300 hcert'.hzone.hL0⟩, ?_⟩
    · unfold flankSplitRecord
      have hm5 : m = V10ExpectedMeta 505 := by simp [m, h505]
      split_ifs with hsl
      · refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact congrArg V10NodeMeta.W_lo hm5
        · exact congrArg V10NodeMeta.hiT_delta hm5
        · exact hsp.2.1.symm.trans (congrArg V10NodeMeta.bLo hm5)
        · exact hsp.2.2.symm.trans (congrArg V10NodeMeta.bHi hm5)
        · exact congrArg (fun x => x.flL.tag) hm5
        · exact congrArg (fun x => x.flR.tag) hm5
        · exact congrArg V10NodeMeta.leftAnc hm5
        · exact congrArg V10NodeMeta.rightAnc hm5
        · exact (hjsink.symm.trans (congrArg V10NodeMeta.isSink hm5))
        · exact congrArg V10NodeMeta.geom hm5
      · have h59 := v10_505_509_meta
        refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact (congrArg V10NodeMeta.W_lo hm5).trans h59.2.1.symm
        · exact (congrArg V10NodeMeta.hiT_delta hm5).trans h59.2.2.1.symm
        · exact h59.2.2.2.2.2.2.2.2.2.2.1.symm
        · exact h59.2.2.2.2.2.2.2.2.2.2.2.symm
        · exact (congrArg (fun x => x.flL.tag) hm5).trans (congrArg V10FlankMeta.tag h59.2.2.2.1.symm)
        · exact (congrArg (fun x => x.flR.tag) hm5).trans (congrArg V10FlankMeta.tag h59.2.2.2.2.1.symm)
        · exact (congrArg V10NodeMeta.leftAnc hm5).trans h59.2.2.2.2.2.1.symm
        · exact (congrArg V10NodeMeta.rightAnc hm5).trans h59.2.2.2.2.2.2.1.symm
        · exact (hjsink.symm.trans (congrArg V10NodeMeta.isSink hm5)).trans h59.2.2.2.2.2.2.2.2.1.symm
        · exact (congrArg V10NodeMeta.geom hm5).trans h59.2.2.2.2.2.2.2.2.2.1.symm
    · unfold flankSplitRecord v10DPCanon
      have hc5 : (V10ExpectedMeta 505).canonId = cid :=
        (congrArg V10NodeMeta.canonId (show m = V10ExpectedMeta 505 by simp [m, h505])).symm.trans hjc
      split_ifs
      · exact hc5
      · exact v10_505_509_meta.1.trans hc5
  · have hsp := hrow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [h505, ↓reduceIte] at hsp
    refine ⟨⟨cls, 0, m.hiT_delta⟩, ⟨hclsOK, ?_, flankBinOK_full hΔ0 hcert'.hzone.hL0⟩, hjc⟩
    exact ⟨by change j.val < 510; omega, rfl, rfl, hsp.1.symm, hsp.2.symm, rfl, rfl, rfl, rfl,
      hjsink.symm, rfl⟩

/-! ### Exact sink records (`363`, `356`, `249`, `250`) and `triD1` (`0`) -/

noncomputable def v10SinkRecord (sid : ℕ) : V10ClassRecord :=
  let m := V10ExpectedMeta sid
  ⟨mkClassV9 sid m.W_lo 0 [(0, 0)] .none .none 0 0 ∅ ∅ false false true
    m.leftAnc m.rightAnc m.geom, 0, 0⟩

theorem realize_bigCW_sink (hT : ((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r) :
    V10RealizedRecord C r (v10SinkRecord 363) ∧ (v10SinkRecord 363).cls.nodeId = 363 := by
  refine ⟨⟨?_, ?_, flankBinOK_full le_rfl le_rfl⟩, rfl⟩
  · exact bigCW_sink_classOK hT (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  · constructor <;> first | rfl | decide

theorem realize_s4_both_tri_sink (hT : ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r)
    (hLA : LeftAnchorOK C r) (hRA : RightAnchorOK C r) :
    V10RealizedRecord C r (v10SinkRecord 356) ∧ (v10SinkRecord 356).cls.nodeId = 356 := by
  refine ⟨⟨?_, ?_, flankBinOK_full le_rfl le_rfl⟩, rfl⟩
  · exact s4_sink_classOK hT (fun _ => hLA) (fun _ => hRA)
  · constructor <;> first | rfl | decide

theorem realize_s4_Ltri_sink (hT : ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r)
    (hLA : LeftAnchorOK C r) :
    V10RealizedRecord C r (v10SinkRecord 249) ∧ (v10SinkRecord 249).cls.nodeId = 249 := by
  refine ⟨⟨?_, ?_, flankBinOK_full le_rfl le_rfl⟩, rfl⟩
  · exact s4_sink_classOK hT (fun _ => hLA) (fun h => absurd h (by decide))
  · constructor <;> first | rfl | decide

theorem realize_s4_Rtri_sink (hT : ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r)
    (hRA : RightAnchorOK C r) :
    V10RealizedRecord C r (v10SinkRecord 250) ∧ (v10SinkRecord 250).cls.nodeId = 250 := by
  refine ⟨⟨?_, ?_, flankBinOK_full le_rfl le_rfl⟩, rfl⟩
  · exact s4_sink_classOK hT (fun h => absurd h (by decide)) (fun _ => hRA)
  · constructor <;> first | rfl | decide

theorem realize_triD1 (hlen : intLen C r = 1) (htri : isTriEdge M.X C (deg3Idx C r)) :
    ∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ v10DPCanon q.cls.nodeId = 0 := by
  have hfam : IntervalNodeFamily C r .triD1 := .triD1 hlen htri
  have hanc := triD1_anchors hfam
  have h0 := (OuterGeomBridge.triD1_intTEff_eq_zero C r hlen htri).2
  apply realize_of_canon (cid := 0) (by decide) (c1_h0_cert hfam)
  · rw [h0]; change (0 : ℝ) < ((1200 : ℤ) : ℝ) * ddeg; positivity
  · exact triD1_flags hlen htri
  · change 1 ≤ intLen C r; omega
  · intro _; exact hanc.1
  · intro _; exact hanc.2

/-! ## Section B: Exact finite lookup tables for all 11 non-M1 families -/

/-- Generic lookup into a compact `(canonId, items)` table. -/
def v10Lookup {α : Type*} [BEq α] (tbl : List (ℕ × List α)) (x : α) : Option ℕ :=
  match tbl.find? (fun p => p.2.any (· == x)) with
  | some p => some p.1
  | none => none

/-- Generic soundness bridge for `v10Lookup`. -/
theorem v10Lookup_spec {α : Type*} [BEq α] [LawfulBEq α] {tbl : List (ℕ × List α)} {x : α} {cid : ℕ}
    (h : v10Lookup tbl x = some cid)
    {P : ℕ → Prop} {Q : ℕ → α → Prop}
    (hall : ∀ p ∈ tbl, P p.1 ∧ ∀ y ∈ p.2, Q p.1 y) :
    P cid ∧ Q cid x := by
  unfold v10Lookup at h
  cases hf : tbl.find? (fun p => p.2.any (· == x)) with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h
    injection h with hcid
    subst hcid
    have hmem := List.mem_of_find?_eq_some hf
    have hany := List.find?_some hf
    obtain ⟨y, hy, hyx⟩ := List.any_eq_true.mp hany
    have heq : y = x := eq_of_beq hyx
    subst heq
    exact ⟨(hall p hmem).1, (hall p hmem).2 y hy⟩

/-- Exact expected metadata specification for a non-M1 non-sink canonical node. -/
def V10CanonHasMeta (cid : ℕ) (W : ℤ) (flL flR : V10FlankMeta)
    (la ra : ℕ) (t0 tL : Bool) : Prop :=
  V10CanonSpec cid ∧
    (V10ExpectedMeta cid).W_lo = W ∧
    (V10ExpectedMeta cid).flL = flL ∧
    (V10ExpectedMeta cid).flR = flR ∧
    (V10ExpectedMeta cid).leftAnc = la ∧
    (V10ExpectedMeta cid).rightAnc = ra ∧
    (V10ExpectedMeta cid).t0 = t0 ∧
    (V10ExpectedMeta cid).tL = tL

instance (cid : ℕ) (W : ℤ) (flL flR : V10FlankMeta) (la ra : ℕ) (t0 tL : Bool) :
    Decidable (V10CanonHasMeta cid W flL flR la ra t0 tL) := by
  unfold V10CanonHasMeta; infer_instance

/-- 1. `clean_h0` (`hReal = 0`, `D ∈ {7, 8, 9, 15}`, both flanks free). -/
def cleanH0Canon (D : ℕ) : Option ℕ :=
  match D with
  | 7 => some 3 | 8 => some 6 | 9 => some 9 | 15 => some 12 | _ => none

/-- 2. `clean_h1` control subclasses. -/
inductive H1Cls where
  | r0 | mid_bf | mid_1x | L_02tau_bf | L_02tau_1x | L_1tau | R_02tau_bf | R_02tau_1x | R_1tau
  deriving DecidableEq, Repr

def H1Cls.W : H1Cls → ℤ
  | .r0 | .mid_1x | .L_02tau_1x | .R_02tau_1x => 300
  | .mid_bf | .L_02tau_bf | .L_1tau | .R_02tau_bf | .R_1tau => 265

def H1Cls.flL : H1Cls → V10FlankMeta
  | .r0 | .L_02tau_bf | .L_02tau_1x => .none
  | .mid_bf | .mid_1x | .R_02tau_bf | .R_02tau_1x | .R_1tau => .plain
  | .L_1tau => .oneTau (-265)

def H1Cls.flR : H1Cls → V10FlankMeta
  | .r0 | .R_02tau_bf | .R_02tau_1x => .none
  | .mid_bf | .mid_1x | .L_02tau_bf | .L_02tau_1x | .L_1tau => .plain
  | .R_1tau => .oneTau (-265)

def cleanH1Table : H1Cls → List (ℕ × List ℕ)
  | .r0 => [(15, [7]), (31, [8]), (47, [9]), (69, [15])]
  | .mid_bf => [(33, [8]), (49, [9]), (65, [10]), (67, [13]), (71, [15]), (87, [16]), (91, [11, 12, 14, 17, 18, 19, 21, 23, 24, 25])]
  | .mid_1x => [(73, [15]), (89, [16]), (93, [17, 23])]
  | .L_02tau_bf => [(17, [7]), (35, [8]), (51, [9]), (75, [15])]
  | .L_02tau_1x => [(19, [7]), (37, [8]), (53, [9]), (77, [15])]
  | .L_1tau => [(21, [7]), (39, [8]), (55, [9]), (79, [15])]
  | .R_02tau_bf => [(24, [7]), (41, [8]), (58, [9]), (81, [15])]
  | .R_02tau_1x => [(26, [7]), (43, [8]), (60, [9]), (83, [15])]
  | .R_1tau => [(28, [7]), (45, [8]), (62, [9]), (85, [15])]

def cleanH1Canon (cls : H1Cls) (D : ℕ) : Option ℕ := v10Lookup (cleanH1Table cls) D

/-- 3. `ch2A` (`CleanStrip`, no `st3`, `r_tot ≤ 2`) control subclasses. -/
inductive Ch2ACls where
  | r01 | mid_ov1x | L_ov1x | R_ov1x | LR_ov1x | mid_d2b
  | L_d2b_02tau | L_d2b_1tau | R_d2b_02tau | R_d2b_1tau
  | LR_d2b_FF | LR_d2b_FT | LR_d2b_TF | LR_d2b_TT
  deriving DecidableEq, Repr

def Ch2ACls.W : Ch2ACls → ℤ
  | .r01 | .mid_ov1x | .L_ov1x | .R_ov1x | .LR_ov1x => 0
  | .mid_d2b | .L_d2b_02tau | .L_d2b_1tau | .R_d2b_02tau | .R_d2b_1tau
  | .LR_d2b_FF | .LR_d2b_FT | .LR_d2b_TF | .LR_d2b_TT => -71

def Ch2ACls.flL : Ch2ACls → V10FlankMeta
  | .r01 | .L_ov1x | .LR_ov1x | .L_d2b_02tau | .LR_d2b_FF | .LR_d2b_FT => .none
  | .mid_ov1x | .R_ov1x | .mid_d2b | .R_d2b_02tau | .R_d2b_1tau => .plain
  | .L_d2b_1tau | .LR_d2b_TF | .LR_d2b_TT => .oneTau (-264)

def Ch2ACls.flR : Ch2ACls → V10FlankMeta
  | .r01 | .R_ov1x | .LR_ov1x | .R_d2b_02tau | .LR_d2b_FF | .LR_d2b_TF => .none
  | .mid_ov1x | .L_ov1x | .mid_d2b | .L_d2b_02tau | .L_d2b_1tau => .plain
  | .R_d2b_1tau | .LR_d2b_FT | .LR_d2b_TT => .oneTau (-264)

def ch2ATable : Ch2ACls → List (ℕ × List ℕ)
  | .r01 => [(269, [7, 8]), (270, [9, 10, 13, 15, 16]), (271, [11, 12, 14, 17, 18, 19, 21, 23, 24, 25])]
  | .mid_ov1x => [(272, [8, 9, 10, 13, 15, 16]), (273, [11, 12, 14, 17, 18, 19, 21, 23, 24, 25]), (274, [20, 22, 26, 27, 29, 31, 32, 33, 35, 37, 38, 39, 28, 34])]
  | .L_ov1x => [(278, [7, 8, 9, 15]), (279, [10, 13, 16]), (280, [11, 14, 17, 23]), (281, [12, 18, 19, 21, 24, 25])]
  | .R_ov1x => [(288, [7, 8, 9, 15]), (289, [10, 13, 16]), (290, [11, 14, 17, 23]), (291, [12, 18, 19, 21, 24, 25])]
  | .LR_ov1x => [(298, [7, 8]), (299, [9, 15])]
  | .mid_d2b => [(275, [11, 12, 13, 14, 15, 16, 17, 18, 23]), (276, [19, 20, 21, 22, 24, 25, 26, 27, 31, 32, 33]), (277, [28, 29, 30, 34, 35, 36, 37, 38, 39, 40, 41, 42])]
  | .L_d2b_02tau => [(282, [9, 15]), (283, [10, 13, 16]), (284, [11, 12, 14, 17, 18, 23]), (285, [19, 21, 24, 25])]
  | .L_d2b_1tau => [(286, [10, 13, 15, 16]), (287, [11, 12, 14, 17, 18, 19, 21, 23, 24, 25])]
  | .R_d2b_02tau => [(292, [9, 15]), (293, [10, 13, 16]), (294, [11, 12, 14, 17, 18, 23]), (295, [19, 21, 24, 25])]
  | .R_d2b_1tau => [(296, [10, 13, 15, 16]), (297, [11, 12, 14, 17, 18, 19, 21, 23, 24, 25])]
  | .LR_d2b_FF => [(300, [7]), (301, [8]), (302, [9, 15])]
  | .LR_d2b_FT => [(303, [8]), (304, [9, 15])]
  | .LR_d2b_TF => [(305, [8]), (306, [9, 15])]
  | .LR_d2b_TT => [(307, [9]), (309, [15])]

def ch2ACanon (cls : Ch2ACls) (D : ℕ) : Option ℕ := v10Lookup (ch2ATable cls) D

/-- 4. `ch2B` (`CleanStrip`, `∃ st3`, `r_lag = r_post = 0`). -/
def ch2BTable : Bool → Bool → List (ℕ × List (ℕ × ℕ))
  | false, false => [
      (254, [(1, 3), (3, 1)]),
      (255, [(0, 0)])
    ]
  | false, true => [
      (256, [(0, 4), (1, 3), (1, 4), (2, 2), (2, 3), (3, 2), (3, 3), (3, 9)]),
      (257, [(0, 6)]),
      (258, [(0, 5), (0, 12), (1, 5), (1, 6), (1, 9), (1, 11), (1, 12), (2, 4), (2, 5), (2, 8), (2, 10), (2, 11), (3, 4), (3, 5), (3, 7), (3, 8), (3, 10), (3, 11), (3, 17)]),
      (259, [(0, 7), (0, 8), (0, 10), (0, 14)])
    ]
  | true, false => [
      (260, [(2, 2), (2, 3), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (9, 3)]),
      (261, [(6, 0)]),
      (262, [(4, 2), (4, 3), (5, 0), (5, 1), (5, 2), (5, 3), (6, 1), (7, 3), (8, 2), (8, 3), (9, 1), (10, 2), (10, 3), (11, 1), (11, 2), (11, 3), (12, 0), (12, 1), (17, 3), (7, 1), (13, 1)]),
      (263, [(7, 0), (8, 0), (10, 0), (14, 0)])
    ]
  | true, true => [
      (264, [(2, 2), (2, 3), (2, 4), (2, 10), (3, 2), (3, 3), (3, 4), (3, 7), (3, 9), (3, 10), (4, 2), (4, 3), (4, 6), (4, 8), (4, 9), (6, 4), (6, 6), (7, 3), (8, 4), (9, 3), (9, 4), (10, 2), (10, 3)]),
      (265, [(4, 4), (4, 7), (4, 10), (5, 5), (5, 6), (5, 7), (6, 5), (6, 7), (6, 8), (7, 4), (7, 5), (7, 6), (8, 6), (9, 9), (10, 4), (10, 10)]),
      (266, [(2, 5), (2, 6), (2, 8), (2, 9), (2, 11), (2, 12), (2, 18), (3, 5), (3, 6), (3, 8), (3, 11), (3, 12), (3, 13), (3, 15), (3, 17), (3, 18), (4, 5), (4, 11), (4, 12), (4, 14), (4, 16), (4, 17), (4, 18), (6, 12), (6, 14), (7, 11), (8, 5), (8, 12), (9, 5), (9, 6), (9, 11), (9, 12), (10, 5), (10, 6), (10, 8), (10, 11), (11, 5)]),
      (267, [(5, 2), (5, 3), (5, 4), (5, 8), (5, 9), (5, 10), (5, 11), (6, 2), (6, 3), (6, 9), (6, 10), (8, 2), (8, 3), (8, 10), (9, 2), (11, 2), (11, 3), (11, 4), (11, 7), (11, 9), (11, 10), (12, 2), (12, 3), (12, 4), (12, 6), (12, 8), (12, 9), (13, 3), (14, 4), (14, 6), (15, 3), (16, 4), (17, 3), (17, 4), (18, 2), (18, 3), (18, 4)]),
      (268, [(4, 13), (4, 15), (5, 12), (5, 13), (5, 14), (5, 15), (5, 16), (5, 17), (5, 18), (6, 11), (6, 13), (6, 15), (6, 16), (6, 17), (6, 18), (7, 7), (7, 8), (7, 9), (7, 12), (7, 13), (7, 14), (8, 7), (8, 8), (8, 9), (8, 11), (8, 14), (8, 18), (9, 7), (9, 8), (9, 10), (9, 13), (9, 17), (10, 9), (10, 12), (10, 18), (11, 6), (11, 8), (11, 11), (11, 12), (11, 13), (11, 15), (11, 17), (11, 18), (12, 5), (12, 7), (12, 10), (12, 11), (12, 12), (12, 14), (12, 16), (12, 17), (12, 18), (13, 4), (13, 5), (13, 6), (13, 7), (13, 9), (13, 11), (13, 17), (14, 5), (14, 7), (14, 8), (14, 12), (14, 14), (14, 18), (15, 4), (15, 5), (15, 6), (15, 11), (15, 17), (16, 5), (16, 6), (16, 12), (16, 18), (17, 5), (17, 6), (17, 9), (17, 11), (17, 12), (17, 13), (17, 15), (17, 17), (17, 18), (18, 5), (18, 6), (18, 8), (18, 10), (18, 11), (18, 12), (18, 14), (18, 16), (18, 17), (18, 18), (7, 15), (13, 8), (13, 15), (3, 19), (4, 19), (5, 19), (11, 19), (17, 19), (19, 3), (19, 4), (19, 5), (19, 11), (19, 17)])
    ]

def ch2BCanon (lf rf : Bool) (Lm Rm : ℕ) : Option ℕ := v10Lookup (ch2BTable lf rf) (Lm, Rm)

/-- 5. Single-defect endpoint families (`A5`, `Ant`, `m5e`, `mnte`), `h = 2` and `h = 3`. -/
inductive EndKind where | a5 | ant | m5e | mnte deriving DecidableEq, Repr
inductive H3Cls where | r0 | tau_bf | free_bf | free_1x deriving DecidableEq, Repr

def EndKind.la : EndKind → ℕ | .a5 | .ant => 0 | .m5e | .mnte => 1
def EndKind.ra : EndKind → ℕ | .a5 | .ant => 1 | .m5e | .mnte => 0
def EndKind.t0 : EndKind → Bool | .a5 | .m5e | .mnte => true | .ant => false
def EndKind.tL : EndKind → Bool | .a5 | .ant | .m5e => true | .mnte => false
def EndKind.lenOf : EndKind → ℕ → ℕ
  | .a5, n | .ant, n => n
  | .m5e, n | .mnte, n => n + 2
def EndKind.h2FlL : EndKind → Bool → V10FlankMeta
  | .a5, _ | .ant, _ => .none
  | .m5e, fl | .mnte, fl => if fl then .plain else .none
def EndKind.h2FlR : EndKind → Bool → V10FlankMeta
  | .a5, fl | .ant, fl => if fl then .plain else .none
  | .m5e, _ | .mnte, _ => .none
def H3Cls.W : H3Cls → ℤ | .r0 | .free_1x => -300 | .tau_bf | .free_bf => -335
def H3Cls.sideFlank : H3Cls → V10FlankMeta
  | .r0 => .none | .tau_bf => .twoTau (-265) | .free_bf | .free_1x => .plain
def EndKind.h3FlL : EndKind → H3Cls → V10FlankMeta
  | .a5, _ | .ant, _ => .none | .m5e, c | .mnte, c => c.sideFlank
def EndKind.h3FlR : EndKind → H3Cls → V10FlankMeta
  | .a5, c | .ant, c => c.sideFlank | .m5e, _ | .mnte, _ => .none

def endH2Table : EndKind → Bool → List (ℕ × List ℕ)
  | .a5, false => [(97, [3])]
  | .a5, true => [(100, [7, 9]), (103, [8, 10, 11, 13, 15, 17])]
  | .ant, false => [(106, [3])]
  | .ant, true => [(109, [7]), (112, [9]), (115, [8]), (118, [10, 11, 13, 15, 17])]
  | .m5e, false => [(121, [1])]
  | .m5e, true => [(124, [5, 7]), (127, [6, 8, 9, 11, 13, 15])]
  | .mnte, false => [(130, [1])]
  | .mnte, true => [(133, [5]), (136, [7]), (139, [6]), (142, [8, 9, 11, 13, 15])]

def endH2Canon (k : EndKind) (fl : Bool) (n : ℕ) : Option ℕ := v10Lookup (endH2Table k fl) n

def endH3SetTable : EndKind → List (ℕ × List ℕ)
  | .a5 => [(157, [3, 20, 21, 22, 23, 24, 25, 26, 27])]
  | .ant => [(187, [23]), (189, [3, 20, 21, 22, 24, 25, 26, 27])]
  | .m5e => [(203, [1, 18, 19, 20, 21, 22, 23, 24, 25])]
  | .mnte => [(233, [21]), (235, [1, 18, 19, 20, 22, 23, 24, 25])]

def endH3SetCanon (k : EndKind) (n : ℕ) : Option ℕ := v10Lookup (endH3SetTable k) n

def endH3ClsTable : EndKind → H3Cls → List (ℕ × List ℕ)
  | .a5, .r0 => [(145, [7, 9]), (147, [8, 10, 11, 13, 15, 17])]
  | .a5, .tau_bf => [(149, [7, 8, 9, 10, 11, 13, 15, 17])]
  | .a5, .free_bf => [(153, [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])]
  | .a5, .free_1x => [(155, [9, 10, 11, 13, 15, 16, 17, 18, 19])]
  | .ant, .r0 => [(159, [7]), (161, [9]), (163, [8]), (165, [10, 11, 13, 15, 17])]
  | .ant, .tau_bf => [(167, [7, 8]), (171, [9, 10, 11, 13, 15, 17])]
  | .ant, .free_bf => [(175, [7, 8, 9, 15]), (179, [10, 11, 12, 13, 14, 16, 17, 18]), (183, [19])]
  | .ant, .free_1x => [(177, [9, 15]), (181, [10, 11, 13, 16, 17, 18]), (185, [19])]
  | .m5e, .r0 => [(191, [5, 7]), (193, [6, 8, 9, 11, 13, 15])]
  | .m5e, .tau_bf => [(195, [5, 6, 7, 8, 9, 11, 13, 15])]
  | .m5e, .free_bf => [(199, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17])]
  | .m5e, .free_1x => [(201, [7, 8, 9, 11, 13, 14, 15, 16, 17])]
  | .mnte, .r0 => [(205, [5]), (207, [7]), (209, [6]), (211, [8, 9, 11, 13, 15])]
  | .mnte, .tau_bf => [(213, [5, 6]), (217, [7, 8, 9, 11, 13, 15])]
  | .mnte, .free_bf => [(221, [5, 6, 7, 13]), (225, [8, 9, 10, 11, 12, 14, 15, 16]), (229, [17])]
  | .mnte, .free_1x => [(223, [7, 13]), (227, [8, 9, 11, 14, 15, 16]), (231, [17])]

def endH3ClsCanon (k : EndKind) (cls : H3Cls) (n : ℕ) : Option ℕ := v10Lookup (endH3ClsTable k cls) n

/-- 6. Double-end families (`E5_5`, `E5_nt`, `Ent_5`, `Ent_nt`, `k = intLen - 2`). -/
def doubleEndTable : Bool → Bool → List (ℕ × List ℕ)
  | true, true => [(237, [0, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22])]
  | true, false => [(239, [4, 5, 6, 7]), (241, [0, 2, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22])]
  | false, true => [(242, [4, 5, 6, 7]), (244, [0, 2, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22])]
  | false, false => [(245, [4]), (247, [5, 6, 7]), (248, [0, 2, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22])]

def doubleEndCanon (t0 tL : Bool) (k : ℕ) : Option ℕ := v10Lookup (doubleEndTable t0 tL) k

/-- 7. Interior degree-5 (`m5i_v10`, `intLen = L4 + R4 + 2`). -/
def m5iTable : Bool → Bool → List (ℕ × List (ℕ × ℕ))
  | false, false => []
  | false, true => [
      (311, [(1, 3), (1, 4), (1, 5), (1, 11), (2, 3), (2, 4)]),
      (312, [(1, 6), (1, 7), (1, 9), (1, 10), (1, 12), (1, 13), (1, 19), (2, 5), (2, 6), (2, 9), (2, 11), (2, 12)])
    ]
  | true, false => [
      (313, [(3, 1), (3, 2), (4, 1), (4, 2), (5, 1), (11, 1)]),
      (314, [(5, 2), (6, 1), (6, 2), (7, 1), (9, 1), (9, 2), (10, 1), (11, 2), (12, 1), (12, 2), (13, 1), (19, 1)])
    ]
  | true, true => [
      (315, [(3, 3), (3, 4), (3, 5), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 3), (4, 4), (4, 5), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (6, 5), (6, 7), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7), (7, 8), (7, 9), (7, 10), (7, 11), (7, 12), (7, 13), (8, 3), (8, 4), (8, 5), (8, 7), (9, 3), (9, 4), (9, 5), (9, 7), (9, 9), (9, 11), (10, 3), (10, 4), (10, 5), (10, 7), (10, 11), (11, 3), (11, 4), (11, 5), (11, 7), (11, 9), (11, 10), (12, 7), (13, 7)]),
      (316, [(5, 12), (5, 14), (5, 15), (6, 6), (6, 8), (6, 9), (6, 11), (6, 15), (7, 14), (8, 6), (8, 8), (8, 9), (8, 11), (8, 12), (8, 13), (9, 6), (9, 8), (9, 10), (9, 12), (9, 13), (10, 9), (10, 10), (11, 6), (11, 8), (11, 11), (12, 5), (12, 8), (12, 9), (13, 8), (13, 9), (14, 5), (14, 7), (15, 5), (15, 6)]),
      (317, [(3, 6), (3, 12), (3, 13), (3, 14), (3, 15), (3, 16), (3, 17), (3, 18), (3, 19), (3, 20), (4, 6), (4, 12), (4, 13), (4, 14), (4, 15), (4, 16), (4, 17), (4, 18), (4, 19), (4, 20), (5, 13), (5, 16), (5, 17), (5, 18), (5, 19), (6, 13), (7, 15), (7, 16), (7, 17), (7, 18), (7, 19), (7, 20), (7, 21), (8, 15), (9, 15), (9, 16), (9, 17), (9, 19), (10, 6), (10, 8), (10, 12), (10, 13), (10, 15), (10, 19), (11, 12), (11, 13), (11, 15), (11, 17), (11, 18), (11, 19), (12, 6), (12, 15), (13, 15), (14, 6)]),
      (318, [(6, 3), (6, 4), (6, 10), (6, 12), (6, 14), (8, 10), (12, 3), (12, 4), (12, 10), (12, 11), (13, 3), (13, 4), (13, 5), (13, 6), (13, 10), (13, 11), (14, 3), (14, 4), (15, 3), (15, 4), (15, 7), (15, 8), (15, 9), (15, 10), (15, 11), (15, 12), (15, 13), (16, 3), (16, 4), (16, 5), (16, 7), (16, 9), (17, 3), (17, 4), (17, 5), (17, 7), (17, 9), (17, 11), (18, 3), (18, 4), (18, 5), (18, 7), (18, 11), (19, 3), (19, 4), (19, 5), (19, 7), (19, 9), (19, 10), (19, 11), (20, 3), (20, 4), (20, 7), (21, 7)]),
      (319, [(5, 20), (5, 22), (5, 23), (6, 16), (6, 17), (6, 18), (6, 19), (6, 20), (6, 22), (6, 23), (7, 22), (8, 14), (8, 16), (8, 17), (8, 18), (8, 19), (8, 20), (8, 21), (9, 14), (9, 18), (9, 20), (9, 21), (9, 22), (9, 23), (10, 16), (10, 17), (10, 18), (11, 14), (11, 16), (11, 20), (11, 21), (11, 22), (11, 23), (12, 12), (12, 13), (12, 14), (12, 16), (12, 17), (12, 18), (12, 19), (12, 20), (12, 22), (12, 23), (13, 12), (13, 13), (13, 14), (13, 16), (13, 17), (13, 18), (13, 19), (13, 20), (13, 21), (13, 22), (14, 8), (14, 9), (14, 11), (14, 12), (14, 13), (14, 14), (14, 15), (14, 16), (14, 17), (14, 18), (14, 19), (14, 20), (15, 14), (15, 15), (15, 16), (15, 17), (15, 18), (15, 19), (15, 20), (15, 21), (15, 22), (16, 6), (16, 8), (16, 10), (16, 11), (16, 12), (16, 13), (16, 14), (16, 15), (16, 16), (16, 17), (16, 18), (16, 19), (17, 6), (17, 8), (17, 10), (17, 12), (17, 13), (17, 14), (17, 15), (17, 16), (17, 17), (17, 18), (17, 19), (17, 20), (18, 6), (18, 8), (18, 9), (18, 10), (18, 12), (18, 13), (18, 14), (18, 15), (18, 16), (18, 17), (18, 18), (18, 19), (18, 20), (19, 6), (19, 8), (19, 12), (19, 13), (19, 14), (19, 15), (19, 16), (19, 17), (19, 18), (19, 19), (19, 20), (20, 5), (20, 6), (20, 8), (20, 9), (20, 11), (20, 12), (20, 13), (20, 14), (20, 15), (20, 17), (20, 18), (20, 19), (21, 8), (21, 9), (21, 11), (21, 13), (21, 15), (22, 5), (22, 6), (22, 7), (22, 9), (22, 11), (22, 12), (22, 13), (22, 15), (23, 5), (23, 6), (23, 9), (23, 11), (23, 12)]),
      (320, [(1, 3), (1, 4), (1, 5), (1, 7), (1, 9), (1, 11), (3, 1), (4, 1), (5, 1), (7, 1), (9, 1), (11, 1)]),
      (321, [(1, 1), (1, 6), (1, 8), (1, 10), (1, 12), (1, 13), (6, 1), (8, 1), (10, 1), (12, 1), (13, 1)]),
      (322, [(1, 15), (1, 16), (1, 17), (1, 19), (2, 1)]),
      (323, [(1, 2), (15, 1), (16, 1), (17, 1), (19, 1)]),
      (324, [(1, 14), (1, 18), (1, 20), (1, 21), (1, 22), (14, 1), (18, 1), (20, 1), (21, 1), (22, 1)]),
      (325, [(2, 3), (2, 4), (2, 5), (2, 7), (2, 9), (2, 11), (3, 2), (4, 2), (5, 2), (7, 2), (9, 2), (11, 2)]),
      (326, [(2, 6), (2, 8), (2, 10), (2, 12), (2, 13), (2, 15), (2, 16), (2, 17), (2, 19)]),
      (327, [(6, 2), (8, 2), (10, 2), (12, 2), (13, 2), (15, 2), (16, 2), (17, 2), (19, 2)])
    ]

def m5iCanon (lf rf : Bool) (L4 R4 : ℕ) : Option ℕ := v10Lookup (m5iTable lf rf) (L4, R4)

/-- 8. Interior non-triangular (`mnti_v10`, `intLen = L4 + R4 + 3`). -/
def mntiTable : Bool → Bool → Bool → List (ℕ × List (ℕ × ℕ))
  | false, false, false => []
  | false, false, true => [
      (328, [(0, 4), (1, 3), (1, 4)]),
      (329, [(0, 5), (0, 6), (0, 12), (1, 5), (1, 6), (1, 9), (1, 11), (1, 12)])
    ]
  | false, true, false => [
      (330, [(3, 1), (4, 0), (4, 1)]),
      (331, [(5, 0), (5, 1), (6, 0), (6, 1), (9, 1), (11, 1), (12, 0), (12, 1)])
    ]
  | false, true, true => [
      (332, [(6, 6)]),
      (333, [(3, 9), (4, 7), (4, 8), (4, 9), (5, 6), (7, 5), (7, 6)]),
      (334, [(5, 7), (6, 5), (6, 7), (7, 4), (8, 4), (9, 3), (9, 4)]),
      (335, [(5, 8), (5, 9), (5, 15), (6, 8), (6, 9), (6, 11), (6, 13), (6, 14), (6, 15), (7, 12), (8, 5), (8, 6), (8, 12), (9, 5), (9, 6), (9, 9), (9, 11), (9, 12), (11, 6), (11, 9), (12, 7), (12, 8), (12, 9), (13, 6), (14, 6), (15, 5), (15, 6)])
    ]
  | true, false, false => [
      (336, [(0, 0), (1, 1)])
    ]
  | true, false, true => [
      (337, [(0, 4), (1, 3), (1, 4)]),
      (338, [(0, 6), (1, 5), (1, 9), (1, 11)]),
      (339, [(0, 5), (0, 12), (1, 6), (1, 12)]),
      (340, [(1, 7)]),
      (341, [(0, 7), (0, 8), (0, 10), (0, 14), (1, 8), (1, 10), (1, 13), (1, 15), (1, 17), (1, 19)])
    ]
  | true, true, false => [
      (342, [(3, 1), (4, 0), (4, 1)]),
      (343, [(5, 1), (6, 0), (9, 1), (11, 1)]),
      (344, [(7, 1)]),
      (345, [(5, 0), (6, 1), (12, 0), (12, 1)]),
      (346, [(7, 0), (8, 0), (8, 1), (10, 0), (10, 1), (13, 1), (14, 0), (15, 1), (17, 1), (19, 1)])
    ]
  | true, true, true => [
      (347, [(2, 2), (2, 3), (2, 4), (2, 10), (3, 2), (3, 3), (3, 4), (3, 7), (3, 9), (3, 10), (4, 2), (4, 3), (4, 4), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (5, 5), (5, 7), (6, 4), (6, 6), (7, 3), (7, 4), (7, 5), (7, 7), (8, 4), (9, 3), (9, 4), (10, 2), (10, 3), (10, 4), (10, 10)]),
      (348, [(5, 6), (5, 8), (5, 9), (5, 11), (6, 5), (6, 7), (6, 8), (6, 14), (7, 6), (7, 9), (7, 11), (8, 5), (8, 6), (8, 10), (9, 5), (9, 7), (9, 9), (9, 11), (10, 8), (11, 5), (11, 7), (11, 9), (14, 6)]),
      (349, [(2, 5), (2, 6), (2, 8), (2, 9), (2, 11), (2, 12), (2, 18), (3, 5), (3, 6), (3, 8), (3, 11), (3, 12), (3, 13), (3, 15), (3, 17), (3, 18), (3, 19), (4, 5), (4, 11), (4, 12), (4, 13), (4, 14), (4, 15), (4, 16), (4, 17), (4, 18), (4, 19), (5, 13), (5, 15), (6, 12), (7, 8), (7, 12), (7, 13), (7, 15), (8, 12), (9, 6), (9, 12), (10, 5), (10, 6), (10, 9), (10, 11), (10, 12), (10, 18), (11, 6), (13, 6)]),
      (350, [(5, 2), (5, 3), (5, 4), (5, 10), (6, 2), (6, 3), (6, 9), (6, 10), (6, 11), (6, 13), (8, 2), (8, 3), (8, 7), (9, 2), (9, 10), (11, 2), (11, 3), (11, 4), (11, 10), (12, 2), (12, 3), (12, 4), (12, 6), (12, 7), (12, 8), (12, 9), (12, 10), (13, 3), (13, 4), (13, 5), (13, 7), (14, 4), (15, 3), (15, 4), (15, 5), (15, 7), (16, 4), (17, 3), (17, 4), (18, 2), (18, 3), (18, 4), (18, 10), (19, 3), (19, 4)]),
      (351, [(5, 12), (5, 14), (5, 16), (5, 17), (5, 18), (5, 19), (6, 15), (6, 16), (6, 17), (6, 18), (6, 19), (6, 21), (6, 22), (7, 10), (7, 14), (7, 17), (7, 19), (8, 8), (8, 9), (8, 11), (8, 13), (8, 14), (8, 15), (8, 18), (9, 8), (9, 13), (9, 15), (9, 17), (9, 18), (9, 19), (10, 7), (10, 16), (11, 8), (11, 11), (11, 12), (11, 13), (11, 15), (11, 17), (11, 18), (11, 19), (12, 5), (12, 11), (12, 12), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (12, 21), (12, 22), (13, 8), (13, 9), (13, 11), (13, 12), (13, 13), (13, 15), (13, 17), (13, 18), (13, 19), (14, 5), (14, 7), (14, 8), (14, 12), (14, 14), (14, 18), (15, 6), (15, 8), (15, 9), (15, 11), (15, 12), (15, 13), (15, 15), (15, 17), (15, 18), (15, 19), (16, 5), (16, 6), (16, 10), (16, 12), (16, 16), (16, 18), (17, 5), (17, 6), (17, 7), (17, 9), (17, 11), (17, 12), (17, 13), (17, 15), (17, 17), (17, 18), (17, 19), (18, 5), (18, 6), (18, 8), (18, 9), (18, 11), (18, 12), (18, 13), (18, 14), (18, 15), (18, 16), (18, 17), (18, 18), (18, 19), (19, 5), (19, 6), (19, 7), (19, 9), (19, 11), (19, 12), (19, 13), (19, 15), (19, 17), (19, 18), (19, 19), (21, 6), (21, 12), (22, 6), (22, 12)])
    ]

def mntiCanon (is33 lf rf : Bool) (L4 R4 : ℕ) : Option ℕ := v10Lookup (mntiTable is33 lf rf) (L4, R4)

/-! ### Verified metadata coherence for every family lookup table -/

set_option maxRecDepth 4000 in
theorem cleanH0Canon_meta {D cid : ℕ} (h : cleanH0Canon D = some cid) :
    V10CanonHasMeta cid 600 .plain .plain 1 1 true true ∧ (V10ExpectedMeta cid).dMin ≤ D := by
  unfold cleanH0Canon at h
  split at h
  · injection h with hc; subst hc; decide
  · injection h with hc; subst hc; decide
  · injection h with hc; subst hc; decide
  · injection h with hc; subst hc; decide
  · cases h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cleanH1Canon_meta {cls : H1Cls} {D cid : ℕ} (h : cleanH1Canon cls D = some cid) :
    V10CanonHasMeta cid cls.W cls.flL cls.flR 1 1 true true ∧ (V10ExpectedMeta cid).dMin ≤ D :=
  v10Lookup_spec (P := fun c => V10CanonHasMeta c cls.W cls.flL cls.flR 1 1 true true)
    (Q := fun c d => (V10ExpectedMeta c).dMin ≤ d) h (by cases cls <;> decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ch2ACanon_meta {cls : Ch2ACls} {D cid : ℕ} (h : ch2ACanon cls D = some cid) :
    V10CanonHasMeta cid cls.W cls.flL cls.flR 1 1 true true ∧ (V10ExpectedMeta cid).dMin ≤ D :=
  v10Lookup_spec (P := fun c => V10CanonHasMeta c cls.W cls.flL cls.flR 1 1 true true)
    (Q := fun c d => (V10ExpectedMeta c).dMin ≤ d) h (by cases cls <;> decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ch2BCanon_meta {lf rf : Bool} {Lm Rm cid : ℕ} (h : ch2BCanon lf rf Lm Rm = some cid) :
    V10CanonHasMeta cid 0 (if lf then .plain else .none) (if rf then .plain else .none)
      1 1 true true ∧ (V10ExpectedMeta cid).dMin ≤ Lm + Rm + 3 :=
  v10Lookup_spec
    (P := fun c => V10CanonHasMeta c 0 (if lf then .plain else .none)
      (if rf then .plain else .none) 1 1 true true)
    (Q := fun c p => (V10ExpectedMeta c).dMin ≤ p.1 + p.2 + 3) h
    (by cases lf <;> cases rf <;> decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem endH2Canon_meta {k : EndKind} {fl : Bool} {n cid : ℕ}
    (h : endH2Canon k fl n = some cid) :
    V10CanonHasMeta cid 0 (k.h2FlL fl) (k.h2FlR fl) k.la k.ra k.t0 k.tL ∧
      (V10ExpectedMeta cid).dMin ≤ k.lenOf n :=
  v10Lookup_spec
    (P := fun c => V10CanonHasMeta c 0 (k.h2FlL fl) (k.h2FlR fl) k.la k.ra k.t0 k.tL)
    (Q := fun c d => (V10ExpectedMeta c).dMin ≤ k.lenOf d) h
    (by cases k <;> cases fl <;> decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem endH3SetCanon_meta {k : EndKind} {n cid : ℕ}
    (h : endH3SetCanon k n = some cid) :
    V10CanonHasMeta cid (-300) .none .none k.la k.ra k.t0 k.tL ∧
      (V10ExpectedMeta cid).dMin ≤ k.lenOf n :=
  v10Lookup_spec
    (P := fun c => V10CanonHasMeta c (-300) .none .none k.la k.ra k.t0 k.tL)
    (Q := fun c d => (V10ExpectedMeta c).dMin ≤ k.lenOf d) h (by cases k <;> decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem endH3ClsCanon_meta {k : EndKind} {cls : H3Cls} {n cid : ℕ}
    (h : endH3ClsCanon k cls n = some cid) :
    V10CanonHasMeta cid cls.W (k.h3FlL cls) (k.h3FlR cls) k.la k.ra k.t0 k.tL ∧
      (V10ExpectedMeta cid).dMin ≤ k.lenOf n :=
  v10Lookup_spec
    (P := fun c => V10CanonHasMeta c cls.W (k.h3FlL cls) (k.h3FlR cls) k.la k.ra k.t0 k.tL)
    (Q := fun c d => (V10ExpectedMeta c).dMin ≤ k.lenOf d) h
    (by cases k <;> cases cls <;> decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem doubleEndCanon_meta {t0 tL : Bool} {k cid : ℕ}
    (h : doubleEndCanon t0 tL k = some cid) :
    V10CanonHasMeta cid (-600) .none .none 0 0 t0 tL ∧
      (V10ExpectedMeta cid).dMin ≤ k + 2 :=
  v10Lookup_spec
    (P := fun c => V10CanonHasMeta c (-600) .none .none 0 0 t0 tL)
    (Q := fun c d => (V10ExpectedMeta c).dMin ≤ d + 2) h
    (by cases t0 <;> cases tL <;> decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem m5iCanon_meta {lf rf : Bool} {L4 R4 cid : ℕ}
    (h : m5iCanon lf rf L4 R4 = some cid) :
    V10CanonHasMeta cid 0 (if lf then .plain else .none) (if rf then .plain else .none)
      1 1 true true ∧ (V10ExpectedMeta cid).dMin ≤ L4 + R4 + 2 :=
  v10Lookup_spec
    (P := fun c => V10CanonHasMeta c 0 (if lf then .plain else .none)
      (if rf then .plain else .none) 1 1 true true)
    (Q := fun c p => (V10ExpectedMeta c).dMin ≤ p.1 + p.2 + 2) h
    (by cases lf <;> cases rf <;> decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem mntiCanon_meta {is33 lf rf : Bool} {L4 R4 cid : ℕ}
    (h : mntiCanon is33 lf rf L4 R4 = some cid) :
    V10CanonHasMeta cid (if is33 then -259 else 0)
      (if lf then .plain else .none) (if rf then .plain else .none)
      1 1 true true ∧ (V10ExpectedMeta cid).dMin ≤ L4 + R4 + 3 :=
  v10Lookup_spec
    (P := fun c => V10CanonHasMeta c (if is33 then -259 else 0)
      (if lf then .plain else .none) (if rf then .plain else .none) 1 1 true true)
    (Q := fun c p => (V10ExpectedMeta c).dMin ≤ p.1 + p.2 + 3) h
    (by cases is33 <;> cases lf <;> cases rf <;> decide)

set_option maxRecDepth 4000 in
theorem s3HiCanon_meta :
    (V10CanonHasMeta 352 (-300) .none .none 1 1 true true ∧ (V10ExpectedMeta 352).dMin = 3) ∧
    (V10CanonHasMeta 353 (-300) (.oneTau (-265)) .none 1 1 true true ∧ (V10ExpectedMeta 353).dMin = 3) ∧
    (V10CanonHasMeta 354 (-300) .none (.oneTau (-265)) 1 1 true true ∧ (V10ExpectedMeta 354).dMin = 3) ∧
    (V10CanonHasMeta 355 (-300) (.oneTau (-265)) (.oneTau (-265)) 1 1 true true ∧ (V10ExpectedMeta 355).dMin = 3) ∧
    (V10CanonHasMeta 357 (-300) .none .plain 1 1 true true ∧ (V10ExpectedMeta 357).dMin = 3) ∧
    (V10CanonHasMeta 359 (-300) .plain .none 1 1 true true ∧ (V10ExpectedMeta 359).dMin = 3) ∧
    (V10CanonHasMeta 361 (-300) .plain .plain 1 1 true true ∧ (V10ExpectedMeta 361).dMin = 3) := by
  decide

/-- Realization helper from `V10CanonHasMeta` without repeating field rewrites. -/
theorem realize_of_hasMeta {cid : ℕ} {W : ℤ} {flL flR : V10FlankMeta} {la ra : ℕ} {t0 tL : Bool}
    (hm : V10CanonHasMeta cid W flL flR la ra t0 tL)
    {sL sR : ℝ} {V U : Finset Plane}
    (hcert : V9Cert C r W flL.tag flR.tag sL sR V U)
    (hcap : intTEff C r < (((if la == 1 && ra == 1 then (1200 : ℤ) else (1500 : ℤ)) : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false t0 tL)
    (hdmin : (V10ExpectedMeta cid).dMin ≤ intLen C r)
    (hLA : la = 1 → LeftAnchorOK C r)
    (hRA : ra = 1 → RightAnchorOK C r) :
    ∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ v10DPCanon q.cls.nodeId = cid := by
  obtain ⟨hspec, hW, hflL, hflR, hla, hra, ht0, htL⟩ := hm
  apply realize_of_canon hspec
  · rwa [hW, hflL, hflR]
  · simpa only [v10CanonCap, hla, hra] using hcap
  · rwa [ht0, htL]
  · exact hdmin
  · rw [hla]; exact hLA
  · rw [hra]; exact hRA

/-! ## Section C: Unconditional clean-strip localization, half-vertex `S3_hi_FF_1tau`, and exact trace lemmas -/

/-- The frozen control total counter never decreases along an accepted branch. -/
theorem frozenBranch_total_mono {s : FrozenState} {k : ℕ} {c : V10ColState} {b : FrozenBranch}
    (hb : b ∈ frozenBranches s k c) : s.total ≤ (frozenAdvance s k c b).total := by
  by_cases hc : c = .st0
  · subst hc; simp [frozenAdvance, FrozenState.total, runDefect]
  · simp only [frozenAdvance, hc, ite_false, FrozenState.total, runDefect]
    cases s.has60 <;> cases b.set60 <;> simp <;> omega

theorem v10RawState_total_mono (hS : CleanStrip C r) {n₁ n₂ : ℕ}
    (h12 : n₁ ≤ n₂) (hend : n₂ + 3 ≤ intLen C r) :
    (v10RawState C r n₁).total ≤ (v10RawState C r n₂).total := by
  induction n₂ with
  | zero =>
    have : n₁ = 0 := by omega
    rw [this]
  | succ n ih =>
    by_cases he : n₁ = n + 1
    · rw [he]
    · exact (ih (by omega) (by omega)).trans
        (frozenBranch_total_mono (v10RawBranch_spec hS hend).1)

/-- Along the raw trace, `leftBusy = false` propagates backwards across arbitrary prefixes. -/
theorem v10RawState_leftBusy_mono (hS : CleanStrip C r) {n₁ n₂ : ℕ}
    (h12 : n₁ ≤ n₂) (hend : n₂ + 3 ≤ intLen C r)
    (hb : (v10RawState C r n₂).leftBusy = false) :
    (v10RawState C r n₁).leftBusy = false := by
  induction n₂ with
  | zero =>
    have : n₁ = 0 := by omega
    rwa [this]
  | succ n ih =>
    by_cases he : n₁ = n + 1
    · rwa [he]
    · exact ih (by omega) (by omega)
        (frozenBranch_busy_mono (v10RawBranch_spec hS hend).1 hb)

/-- A positive branch age implies the branch inherited `s.ageStep` with zero new defect. -/
theorem frozenBranch_age_pos_spec {s : FrozenState} {k : ℕ} {c : V10ColState} {b : FrozenBranch}
    (hb : b ∈ frozenBranches s k c) (hpos : 1 ≤ b.age) :
    (frozenAdvance s k c b).total = s.total ∧ 1 ≤ s.total ∧ b.age ≤ s.age + 1 := by
  have he : b.age = (frozenEntry s k c).age := by
    rcases frozenBranch_age_cases hb with h | h | h
    · exact h
    · omega
    · omega
  have hadd0 : (frozenEntry s k c).add = 0 ∧ c ≠ .st3 ∧ (frozenEntry s k c).age = s.ageStep := by
    unfold frozenEntry at he ⊢
    split_ifs at he ⊢ <;> dsimp only at he ⊢ <;> try omega
    exact ⟨rfl, by assumption, rfl⟩
  have hageStep : 1 ≤ s.ageStep := by omega
  have hst : 1 ≤ s.total ∧ s.ageStep ≤ s.age + 1 := by
    unfold FrozenState.ageStep at hageStep ⊢
    split_ifs at hageStep ⊢ with hz
    · omega
    · exact ⟨by omega, by omega⟩
  refine ⟨?_, hst.1, by omega⟩
  by_cases hc0 : c = .st0
  · subst hc0; simp [frozenAdvance, FrozenState.total, runDefect]
  · have hb_zero : b.addTele = 0 ∧ b.set60 = false := by
      unfold frozenBranches at hb
      dsimp only at hb
      simp only [hc0, hadd0.2.1, ite_false] at hb
      split_ifs at hb <;>
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb <;>
        rcases hb with rfl | rfl | rfl <;>
        simp_all [FrozenState.ageStep]
    simp [frozenAdvance, hc0, FrozenState.total, runDefect, hb_zero.1, hb_zero.2]

/-- Age `≥ 2` in the raw trace means no defect occurred in the last two columns, so the
total counter two steps earlier already equals the final total. -/
theorem v10RawState_age_ge_two_lag (hS : CleanStrip C r) {n : ℕ}
    (hend : n + 3 ≤ intLen C r) (hage : 2 ≤ (v10RawState C r n).age) :
    2 ≤ n ∧ (v10RawState C r (n - 2)).total = (v10RawState C r n).total ∧
      1 ≤ (v10RawState C r n).total := by
  cases n with
  | zero => simp [v10RawState, frozenInit] at hage
  | succ m =>
    have hage_b1 : 1 ≤ (v10RawBranch C r m).age := by
      change 1 ≤ (v10RawState C r (m + 1)).age; omega
    have h1 := frozenBranch_age_pos_spec (v10RawBranch_spec hS (n := m) hend).1 hage_b1
    change (v10RawState C r (m + 1)).total = (v10RawState C r m).total ∧ _ ∧
      (v10RawState C r (m + 1)).age ≤ (v10RawState C r m).age + 1 at h1
    cases m with
    | zero =>
      have : (v10RawState C r 0).age = 0 := rfl
      omega
    | succ k =>
      have hage_b2 : 1 ≤ (v10RawBranch C r k).age := by
        change 1 ≤ (v10RawState C r (k + 1)).age; omega
      have h2 := frozenBranch_age_pos_spec (v10RawBranch_spec hS (n := k) (by omega)).1 hage_b2
      change (v10RawState C r (k + 1)).total = (v10RawState C r k).total ∧ _ ∧ _ at h2
      refine ⟨by omega, ?_, by omega⟩
      simpa only [show k + 1 + 1 - 2 = k by omega] using h2.1.symm.trans h1.1.symm

/-- Age growth bound from any step where age `≤ 0` (every defect-creating step). -/
theorem v10RawState_age_le_diff (hS : CleanStrip C r) {n₁ n₂ : ℕ}
    (h12 : n₁ ≤ n₂) (hend : n₂ + 3 ≤ intLen C r)
    (ha0 : (v10RawState C r n₁).age ≤ 0) :
    (v10RawState C r n₂).age ≤ ((n₂ - n₁ : ℕ) : ℤ) := by
  induction n₂ with
  | zero =>
    have : n₁ = 0 := by omega
    subst this; simpa using ha0
  | succ n ih =>
    by_cases he : n₁ = n + 1
    · subst he; simpa using ha0
    · have hb := (v10RawBranch_spec hS hend).1
      by_cases hp : 1 ≤ (v10RawState C r (n + 1)).age
      · have hsp := (frozenBranch_age_pos_spec hb hp).2.2
        have hi := ih (by omega) (by omega)
        change (v10RawState C r (n + 1)).age ≤ (v10RawState C r n).age + 1 at hsp
        omega
      · omega

/-- Unconditional `inOneX ≠ 0` companion lemma (without `hReal ≤ 1`): the multi-upper column
that opened the singleton chain is `.st2` or `.st3`, and `inOneX = 2` forces `3 ≤ a`. -/
theorem v10RawState_oneX_origin (n : ℕ) (hx : (v10RawState C r n).inOneX ≠ 0) :
    ∃ a : ℕ, 1 ≤ a ∧ a < n + 1 ∧ frozenMulti (v10ColState C r a) = true ∧
      (∀ m, a < m → m ≤ n + 1 → v10ColState C r m = .st1X) ∧
      ((v10RawState C r n).inOneX = 2 → 3 ≤ a) := by
  induction n with
  | zero => simp [v10RawState, frozenInit] at hx
  | succ n ih =>
    have hc : v10ColState C r (n + 2) = .st1X := by
      by_contra hn
      simp [v10RawState, frozenAdvance, frozenNextOneX, hn] at hx
    have he : (v10RawState C r (n + 1)).inOneX =
        if frozenMulti (v10ColState C r (n + 1)) then
          (if n + 1 ≤ 2 then 1 else 2) else (v10RawState C r n).inOneX := by
      simp only [v10RawState, frozenAdvance, frozenNextOneX, hc, ite_true]
      rw [← v10RawState_prev n, show n + 2 - 1 = n + 1 by omega]
    by_cases hm : frozenMulti (v10ColState C r (n + 1)) = true
    · refine ⟨n + 1, by omega, by omega, hm, ?_, ?_⟩
      · intro m hma hmn
        have : m = n + 2 := by omega
        simpa only [this] using hc
      · rw [he, ite_eq_left hm]
        split_ifs <;> norm_num; omega
    · have hx0 : (v10RawState C r n).inOneX ≠ 0 := by rwa [he, ite_eq_right hm] at hx
      obtain ⟨a, ha, han, hp, hmid, hflag⟩ := ih hx0
      refine ⟨a, ha, by omega, hp, ?_, ?_⟩
      · intro m ham hmn
        by_cases heq : m = n + 2
        · simpa only [heq] using hc
        · exact hmid m ham (by omega)
      · simpa only [he, ite_eq_right hm] using hflag

/-- Left-localized path accounting: every closed vertex and active path start has index `≥ 2`. -/
inductive V10PathAccountingGe2 (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (m : ℕ) (s : FrozenState) : Prop where
  | idle (S : Finset (Fin (intLen C r - 1)))
      (credit : ConcCredit C r S ((s.rClosed : ℝ) * (300 * ddeg)))
      (supportLo : ∀ j ∈ S, 2 ≤ j.val)
      (supportHi : ∀ j ∈ S, j.val < m)
      (tele : s.rTele = 0) (sixty : s.has60 = false)
      (current : frozenMulti s.prev = false)
      (previous : s.prev ≠ .st0 → frozenMulti s.prevPrev = false)
      (oneX : s.inOneX = 0) (req : s.reqNext = false) (cursor : s.atR = 0) :
      V10PathAccountingGe2 C r m s
  | active (S : Finset (Fin (intLen C r - 1)))
      (credit : ConcCredit C r S ((s.rClosed : ℝ) * (300 * ddeg)))
      (A : V10ActivePaths C r m s)
      (supportLo : ∀ j ∈ S, 2 ≤ j.val)
      (alo : 2 ≤ A.lo)
      (supportHi : ∀ j ∈ S, j.val < A.lo) : V10PathAccountingGe2 C r m s

theorem V10PathAccountingGe2.totalCredit_support (hS : CleanStrip C r) {m : ℕ} {s : FrozenState}
    (hend : m + 2 ≤ intLen C r) (h : V10PathAccountingGe2 C r m s) :
    ∃ S, ConcCredit C r S ((s.total : ℝ) * (300 * ddeg)) ∧
      ∀ j ∈ S, 2 ≤ j.val ∧ j.val < m + 1 := by
  classical
  cases h with
  | idle S hc hlo hhi hk h60 _ _ _ _ _ =>
    exact ⟨S, by simpa [FrozenState.total, runDefect, hk, h60] using hc,
      fun j hj => ⟨hlo j hj, by have := hhi j hj; omega⟩⟩
  | active S hc A hlo halo hhi =>
    have ha := A.credit hS hend
    have hd : Disjoint S (win C r A.lo (m - A.lo - 1 + 2)) := by
      apply Finset.disjoint_left.mpr
      intro j hj hj'
      have hlow := (mem_win.mp hj').1
      have hhigh := hhi j hj
      omega
    refine ⟨S ∪ win C r A.lo (m - A.lo - 1 + 2), ?_, ?_⟩
    · have hh := hc.union ha hd
      convert hh using 1
      simp only [FrozenState.total, Nat.cast_add]
      ring
    · intro j hj
      rcases Finset.mem_union.mp hj with hS' | hW
      · exact ⟨hlo j hS', by have := hhi j hS'; have := A.hlo; have := A.hlast; omega⟩
      · obtain ⟨h1, h2⟩ := mem_win.mp hW
        have := A.hlo; have := A.hlast
        exact ⟨by omega, by omega⟩

theorem V10PathAccountingGe2.step (hS : CleanStrip C r) {m : ℕ} {s : FrozenState}
    {b : FrozenBranch} (A : V10PathAccountingGe2 C r m s) (hm : 2 ≤ m)
    (hend : m + 3 ≤ intLen C r) (hp : s.prev = v10ColState C r m)
    (hback : s.prevPrev = .st2 → 2 ≤ m ∧ v10ColState C r (m - 1) = .st2)
    (hx : s.OneXValid) (hreq : 2 ≤ m → s.reqNext = (v10RouteAt C r (m - 1)).uR)
    (hb : b ∈ frozenBranches s (m + 1) (v10ColState C r (m + 1)))
    (hroute : b.route = v10RouteAt C r m) :
    V10PathAccountingGe2 C r (m + 1)
      (frozenAdvance s (m + 1) (v10ColState C r (m + 1)) b) := by
  by_cases hz : v10ColState C r (m + 1) = .st0
  · rw [hz] at hb ⊢
    obtain ⟨S, hc, hs⟩ := A.totalCredit_support hS (by omega)
    have hr : b.reqNext = false := by
      simpa [frozenBranches] using congrArg FrozenBranch.reqNext (by simpa [frozenBranches] using hb)
    refine .idle S (by simpa only [frozenAdvance, ite_true] using hc)
      (fun j hj => (hs j hj).1) (fun j hj => (hs j hj).2) rfl rfl rfl (fun hh => (hh rfl).elim)
      rfl hr rfl
  cases A with
  | idle S hc hlo hhi hk h60 hcur hprev hx0 hr ha =>
    have ht : s.prev = .st1R → b.budget.exists = true := by
      intro hh
      have ht := merged_of_st1R (by omega) (hp.symm.trans hh)
      have hb' := congrArg V10Route.budget hroute
      change b.budget = _ at hb'
      rw [hb']
      exact (v10RouteAt_exists_iff m).mpr ht
    obtain ⟨hadd, hset, hreq', hat, hnx⟩ := frozenBranch_before_multi hz hcur hprev hx0 hr ha hb ht
    have hclosed : (frozenAdvance s (m + 1) (v10ColState C r (m + 1)) b).rClosed = s.rClosed := by
      simp [frozenAdvance, hz]
    have htele : (frozenAdvance s (m + 1) (v10ColState C r (m + 1)) b).rTele =
        if v10ColState C r (m + 1) = .st3 then 1 else 0 := by
      simp [frozenAdvance, hz, hk, hadd]
    have hsixty : (frozenAdvance s (m + 1) (v10ColState C r (m + 1)) b).has60 =
        (v10ColState C r (m + 1)).is3 := by simp [frozenAdvance, hz, h60, hset]
    by_cases hmulti : frozenMulti (v10ColState C r (m + 1)) = true
    · obtain ⟨B, hB⟩ := V10ActivePaths.start hS (by omega : 1 ≤ m + 1) hend
        rfl hmulti htele hnx (by
          rw [hsixty]
          cases he : v10ColState C r (m + 1) <;> simp [V10ColState.is3])
      refine .active S (by simpa only [hclosed] using hc) B hlo (by omega) ?_
      simpa only [hB, Nat.add_sub_cancel] using hhi
    · refine .idle S (by simpa only [hclosed] using hc) hlo
        (fun j hj => by have := hhi j hj; omega) ?_ ?_ (Bool.eq_false_iff.mpr hmulti)
        (fun _ => hcur) hnx hreq' (by simpa only [frozenAdvance, hz, ite_false] using hat)
      · rw [htele]
        have hn : v10ColState C r (m + 1) ≠ .st3 := by
          intro hh; simp [frozenMulti, hh] at hmulti
        simp [hn]
      · rw [hsixty]
        cases he : v10ColState C r (m + 1) <;> simp_all [V10ColState.is3, frozenMulti]
  | active S hc A hlo halo hhi =>
    have hh : ∃ B : V10ActivePaths C r (m + 1)
        (frozenAdvance s (m + 1) (v10ColState C r (m + 1)) b), B.lo = A.lo := by
      by_cases hmulti : frozenMulti (v10ColState C r (m + 1)) = true
      · exact A.multi hS (by omega) hend hp hback hx hreq hmulti hb hroute
      · exact A.quiet hS (by omega) hend hp hz (Bool.eq_false_iff.mpr hmulti) hb hroute
    obtain ⟨B, hB⟩ := hh
    exact .active S (by simpa only [frozenAdvance, hz, ite_false] using hc) B hlo
      (by rw [hB]; exact halo) (by simpa only [hB] using hhi)

/-- Advance `V10PathAccountingGe2` along consecutive raw-trace steps. -/
theorem v10_raw_accountingGe2_run (hS : CleanStrip C r) {n₁ n₂ : ℕ}
    (hn1 : 1 ≤ n₁) (h12 : n₁ ≤ n₂) (hend : n₂ + 3 ≤ intLen C r)
    (hA : V10PathAccountingGe2 C r (n₁ + 1) (v10RawState C r n₁)) :
    V10PathAccountingGe2 C r (n₂ + 1) (v10RawState C r n₂) := by
  induction n₂ with
  | zero => omega
  | succ n ih =>
    by_cases he : n₁ = n + 1
    · rwa [← he]
    · have hprev := ih (by omega) (by omega)
      obtain ⟨hb, hr⟩ := v10RawBranch_spec hS (n := n) hend
      have hback : (v10RawState C r n).prevPrev = .st2 →
          2 ≤ n + 1 ∧ v10ColState C r (n + 1 - 1) = .st2 := by
        intro hh
        cases n with
        | zero => simp [v10RawState, frozenInit] at hh
        | succ k =>
          refine ⟨by omega, ?_⟩
          simpa only [v10RawState_prevPrev, Nat.add_sub_cancel] using hh
      have hreq : 2 ≤ n + 1 → (v10RawState C r n).reqNext =
          (v10RouteAt C r (n + 1 - 1)).uR := by
        intro _
        simpa only [Nat.add_sub_cancel] using v10RawState_reqRoute hS (by omega : 1 ≤ n) (by omega)
      exact hprev.step hS (by omega) hend (v10RawState_prev n) hback
        (v10RawState_oneXValid n) hreq hb hr

/-- Every `.st3` column sets `has60 = true` in the raw trace (and hence `total ≥ 2`). -/
private theorem v10RawState_st3_has60 (hS : CleanStrip C r) {n : ℕ}
    (hend : n + 3 ≤ intLen C r) (h3 : v10ColState C r (n + 1) = .st3) :
    (v10RawState C r n).has60 = true := by
  cases n with
  | zero => simp [v10RawState, frozenInit, V10ColState.is3, h3]
  | succ k =>
    have hb := (v10RawBranch_spec hS (n := k) hend).1
    change (frozenAdvance (v10RawState C r k) (k + 2) (v10ColState C r (k + 2))
      (v10RawBranch C r k)).has60 = true
    simp only [frozenAdvance, h3, reduceCtorEq, ite_false, Bool.or_eq_true]
    right
    unfold frozenBranches at hb; dsimp only at hb
    simp only [h3, reduceCtorEq, ite_false, ite_true] at hb
    split_ifs at hb <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    · rcases hb with h | h <;> rw [h]
    · rw [hb]

/-- Entry-busy propagates to every branch in `frozenBranches`. -/
private theorem frozenBranch_busy_of_entry_busy {s : FrozenState} {k : ℕ} {c : V10ColState}
    {b : FrozenBranch} (hb : b ∈ frozenBranches s k c)
    (he : (frozenEntry s k c).busy = true) : b.busy = true := by
  unfold frozenBranches at hb; dsimp only at hb
  split_ifs at hb <;>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb <;>
    rcases hb with rfl | rfl | rfl <;> simp [he]

/-- Starting a fresh `V10PathAccountingGe2` at any zero-total multi-upper column `a ≥ 3`. -/
theorem v10_raw_accountingGe2_start_zero (hS : CleanStrip C r) {a : ℕ}
    (ha3 : 3 ≤ a) (hend : a + 2 ≤ intLen C r)
    (hmulti : frozenMulti (v10ColState C r a) = true)
    (hz : (v10RawState C r (a - 1)).total = 0) :
    V10PathAccountingGe2 C r a (v10RawState C r (a - 1)) := by
  have hrc : (v10RawState C r (a - 1)).rClosed = 0 := by unfold FrozenState.total at hz; omega
  have hrt : (v10RawState C r (a - 1)).rTele = 0 := by unfold FrozenState.total runDefect at hz; omega
  have h60 : (v10RawState C r (a - 1)).has60 = false := by
    cases hh : (v10RawState C r (a - 1)).has60 <;> simp_all [FrozenState.total, runDefect]
  have hp : (v10RawState C r (a - 1)).prev = v10ColState C r a := by
    simpa only [show a - 1 + 1 = a by omega] using v10RawState_prev (C := C) (r := r) (a - 1)
  have hne3 : v10ColState C r a ≠ .st3 := by
    intro h3
    have hst := v10RawState_st3_has60 hS (n := a - 1) (by omega)
      (by simpa only [show a - 1 + 1 = a by omega] using h3)
    rw [h60] at hst; cases hst
  have hx0 : (v10RawState C r (a - 1)).inOneX = 0 := by
    by_contra hne
    have hv := v10RawState_oneXValid (C := C) (r := r) (a - 1)
    have h1x : (v10RawState C r (a - 1)).prev = .st1X :=
      hv (Nat.pos_of_ne_zero fun h0 => hne (Fin.ext h0))
    rw [hp] at h1x
    simp [frozenMulti, h1x] at hmulti
  obtain ⟨A, hA⟩ := V10ActivePaths.start hS (by omega) hend hp hmulti
    (by simp [hrt, hne3]) hx0 (by intro hh; rw [h60] at hh; cases hh)
  refine .active ∅ ?_ A (fun _ h => absurd h (Finset.notMem_empty _)) (by omega)
    (fun _ h => absurd h (Finset.notMem_empty _))
  simpa [hrc] using (ConcCredit.empty (C := C) (r := r))

/-- Any transition from `total = 0` to `total > 0` with `leftBusy' = false` either originates
at an earlier multi-upper column `a ≥ 3` (covering `1X`, `|2`, `2!!`, `2!`, non-star `1L`, and
`.st3` after `.st2`) OR directly starts an active `.st3` path at `k ≥ 4`. -/
theorem v10_raw_first_defect_ge2 (hS : CleanStrip C r) {n : ℕ}
    (hend : n + 4 ≤ intLen C r)
    (hz : (v10RawState C r n).total = 0)
    (hpos : 0 < (v10RawState C r (n + 1)).total)
    (hnb : (v10RawState C r (n + 1)).leftBusy = false) :
    V10PathAccountingGe2 C r (n + 2) (v10RawState C r (n + 1)) := by
  obtain ⟨hb, hr⟩ := v10RawBranch_spec hS hend
  set s := v10RawState C r n
  set c := v10ColState C r (n + 2)
  set b := v10RawBranch C r n
  have hrc : s.rClosed = 0 := by unfold FrozenState.total at hz; omega
  have hrt : s.rTele = 0 := by unfold FrozenState.total runDefect at hz; omega
  have h60 : s.has60 = false := by
    cases hh : s.has60 <;> simp_all [FrozenState.total, runDefect]
  have hsp3 : s.prev ≠ .st3 := by
    intro h3
    have hst := v10RawState_st3_has60 hS (n := n) (by omega) ((v10RawState_prev n).symm.trans h3)
    rw [h60] at hst; cases hst
  have hnb_b : b.busy = false := hnb
  have hne0 : c ≠ .st0 := by
    intro h0
    have : (frozenAdvance s (n + 2) .st0 b).total = s.total := by
      simp [frozenAdvance, FrozenState.total, runDefect]
    change (frozenAdvance s (n + 2) c b).total > 0 at hpos
    rw [h0, this, hz] at hpos; omega
  have hmulti : frozenMulti c = true := by
    by_contra hnm
    have hq := frozenBranch_quiet hne0 (Bool.eq_false_iff.mpr hnm) hb (fun h3 => absurd h3 hsp3)
    change 0 < (frozenAdvance s (n + 2) c b).total at hpos
    simp [frozenAdvance, FrozenState.total, runDefect, hne0, hrc, hrt, h60, hq.1, hq.2.1] at hpos
  -- Case 1: `inOneX > 0`
  by_cases hx : s.inOneX ≠ 0
  · have hx2 : s.inOneX = 2 := by
      have hlt := s.inOneX.isLt
      have hx1 : s.inOneX.val ≠ 1 := by
        intro h1
        have he_busy : (frozenEntry s (n + 2) c).busy = true := by
          unfold frozenEntry
          simp only [hmulti, h1, show (1 : ℕ) > 0 by decide, and_self, ite_true, decide_true,
            Bool.or_true]
          split_ifs <;> rfl
        have hb_busy := frozenBranch_busy_of_entry_busy hb he_busy
        rw [hnb_b] at hb_busy; cases hb_busy
      have hx0 : s.inOneX.val ≠ 0 := fun h0 => hx (Fin.ext h0)
      exact Fin.ext (by omega)
    obtain ⟨a, ha1, han, ham, _, ha3⟩ := v10RawState_oneX_origin n hx
    have hza : (v10RawState C r (a - 1)).total = 0 := by
      have hmono := v10RawState_total_mono hS (n₁ := a - 1) (n₂ := n) (by omega) (by omega)
      have hz' : (v10RawState C r n).total = 0 := hz
      omega
    have hstart := v10_raw_accountingGe2_start_zero hS (ha3 hx2) (by omega) ham hza
    have ha_ge : 1 ≤ a - 1 := by have := ha3 hx2; omega
    simpa only [show a - 1 + 1 = a by omega] using
      v10_raw_accountingGe2_run hS (n₁ := a - 1) (n₂ := n + 1) ha_ge (by omega) hend
        (by simpa only [show a - 1 + 1 = a by omega] using hstart)
  push Not at hx
  -- Case 2: `s.prev = .st2`
  by_cases hp2 : s.prev = .st2
  · have hk4 : 4 ≤ n + 2 := by
      by_contra hlt
      have hb_true : b.busy = true := by
        unfold frozenBranches at hb; dsimp only at hb
        have hlt' : n + 2 < 4 := by omega
        by_cases hc3 : c = .st3
        · simp only [hc3, reduceCtorEq, ite_false, ite_true, hlt', decide_true, Bool.or_true] at hb
          split_ifs at hb <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          · rcases hb with hb | hb <;> rw [hb]
          · rw [hb]
        · have hc2 : c = .st2 := by simpa only [frozenMulti, decide_eq_true_eq, hc3, or_false] using hmulti
          have he0 : (frozenEntry s (n + 2) .st2).add = 0 := by
            unfold frozenEntry; simp [hx, hp2]
          simp only [hc2, hp2, reduceCtorEq, ite_false, ite_true, and_self, he0, hlt',
            decide_true, Bool.or_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with hb | hb | hb
          · exfalso; change 0 < (frozenAdvance s (n + 2) c b).total at hpos
            simp [frozenAdvance, FrozenState.total, runDefect, hc2, hrc, hrt, h60, hb] at hpos
          · rw [hb]
          · rw [hb]
      rw [hnb_b] at hb_true; cases hb_true
    have ham : frozenMulti (v10ColState C r (n + 1)) = true := by
      rw [← v10RawState_prev n, hp2]; rfl
    have hstart := v10_raw_accountingGe2_start_zero hS (a := n + 1) (by omega) (by omega) ham
      (by simpa using hz)
    exact v10_raw_accountingGe2_run hS (n₁ := n) (n₂ := n + 1) (by omega) (by omega) hend hstart
  -- Case 3: `s.prev = .st1L` or `.st1R` with `s.prevPrev = .st2` and `k ≥ 5`
  by_cases h1LR : (s.prev = .st1L ∧ s.prevPrev = .st2 ∧ s.reqNext = false ∧ s.atR.val ≠ 2) ∨
      (s.prev = .st1R ∧ s.prevPrev = .st2 ∧ c = .st2)
  · have hk5 : 5 ≤ n + 2 := by
      by_contra hlt
      have hlt' : n + 2 < 5 := by omega
      have hb_true : b.busy = true := by
        rcases h1LR with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
        · have he_busy : (frozenEntry s (n + 2) c).busy = true := by
            unfold frozenEntry
            simp only [hx, Fin.val_zero, gt_iff_lt, lt_self_iff_false, false_and, ite_false,
              h1, h2, h3, h4, hmulti, hlt', ne_eq, not_false_eq_true, and_self, ite_true,
              decide_true, Bool.or_true]
            split_ifs <;> rfl
          exact frozenBranch_busy_of_entry_busy hb he_busy
        · unfold frozenBranches at hb; dsimp only at hb
          have he0 : (frozenEntry s (n + 2) .st2).add = 0 := by unfold frozenEntry; simp [hx, h1]
          simp only [h3, h1, h2, reduceCtorEq, false_and, ite_false, ite_true, and_self, he0, hlt',
            decide_true, Bool.or_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with hb | hb
          · exfalso; change 0 < (frozenAdvance s (n + 2) c b).total at hpos
            simp [frozenAdvance, FrozenState.total, runDefect, h3, hrc, hrt, h60, hb] at hpos
          · rw [hb]
      rw [hnb_b] at hb_true; cases hb_true
    have hp2' : v10ColState C r n = .st2 := by
      have hpp : s.prevPrev = .st2 := by rcases h1LR with ⟨_, h2, _, _⟩ | ⟨_, h2, _⟩ <;> exact h2
      cases n with
      | zero => omega
      | succ k => exact (v10RawState_prevPrev (C := C) (r := r) k).symm.trans hpp
    have ham : frozenMulti (v10ColState C r n) = true := by simp [frozenMulti, hp2']
    have hzn : (v10RawState C r (n - 1)).total = 0 := by
      have hmono := v10RawState_total_mono hS (n₁ := n - 1) (n₂ := n) (by omega) (by omega)
      have hz' : (v10RawState C r n).total = 0 := hz
      omega
    have hstart := v10_raw_accountingGe2_start_zero hS (a := n) (by omega) (by omega) ham hzn
    simpa only [show n - 1 + 1 = n by omega] using
      v10_raw_accountingGe2_run hS (n₁ := n - 1) (n₂ := n + 1) (by omega) (by omega) hend
        (by simpa only [show n - 1 + 1 = n by omega] using hstart)
  -- Case 4: Remaining case MUST be `c = .st3` with `k ≥ 4`, `rTele' = 1`, `has60' = true`!
  · have hc3 : c = .st3 := by
      by_contra hnc3
      have hc2 : c = .st2 := by simpa only [frozenMulti, decide_eq_true_eq, hnc3, or_false] using hmulti
      have he0 : (frozenEntry s (n + 2) .st2).add = 0 := by
        unfold frozenEntry
        simp only [hx, Fin.val_zero, gt_iff_lt, lt_self_iff_false, false_and, ite_false,
          reduceCtorEq]
        split_ifs with hcond
        · exfalso; exact h1LR (Or.inl ⟨hcond.2.2.1, hcond.2.1, hcond.1, hcond.2.2.2.2⟩)
        · rfl
      unfold frozenBranches at hb; dsimp only at hb
      simp only [hc2, reduceCtorEq, ite_false, hsp3, hp2, false_and] at hb
      split_ifs at hb with h1r hpp
      · exact h1LR (Or.inr ⟨h1r.1, hpp, hc2⟩)
      · simp only [List.mem_singleton] at hb
        change 0 < (frozenAdvance s (n + 2) c b).total at hpos
        simp [frozenAdvance, FrozenState.total, runDefect, hc2, hrc, hrt, h60, hb, he0] at hpos
      · simp only [List.mem_singleton] at hb
        change 0 < (frozenAdvance s (n + 2) c b).total at hpos
        simp [frozenAdvance, FrozenState.total, runDefect, hc2, hrc, hrt, h60, hb, he0] at hpos
      · simp only [List.mem_singleton] at hb
        change 0 < (frozenAdvance s (n + 2) c b).total at hpos
        simp [frozenAdvance, FrozenState.total, runDefect, hc2, hrc, hrt, h60, hb, he0] at hpos
    have hk4 : 4 ≤ n + 2 := by
      by_contra hlt
      have hlt' : n + 2 < 4 := by omega
      have hb_true : b.busy = true := by
        unfold frozenBranches at hb; dsimp only at hb
        simp only [hc3, reduceCtorEq, ite_false, ite_true, hlt', decide_true, Bool.or_true] at hb
        split_ifs at hb <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        · rcases hb with hb | hb <;> rw [hb]
        · rw [hb]
      rw [hnb_b] at hb_true; cases hb_true
    have he1 : (frozenEntry s (n + 2) .st3).add = 1 := by
      unfold frozenEntry
      simp only [hx, Fin.val_zero, gt_iff_lt, lt_self_iff_false, false_and, ite_false, ite_true]
      split_ifs with hcond
      · exfalso; exact h1LR (Or.inl ⟨hcond.2.2.1, hcond.2.1, hcond.1, hcond.2.2.2.2⟩)
      · rfl
    have hsp_noR : s.prev.hasR = true → s.prev = .st1R := by
      intro hR
      cases hs : s.prev <;> simp_all [V10ColState.hasR]
    have hadd1 : b.addTele = 1 ∧ b.set60 = true := by
      unfold frozenBranches at hb; dsimp only at hb
      simp only [hc3, reduceCtorEq, ite_false, ite_true] at hb
      split_ifs at hb with hR
      · have h1r : v10ColState C r (n + 1) = .st1R := (v10RawState_prev n).symm.trans (hsp_noR hR)
        have hm := merged_of_st1R (by omega) h1r
        have hex : b.budget.exists = true := by
          have hb' := congrArg V10Route.budget hr
          change b.budget = _ at hb'
          rw [hb']; exact (v10RouteAt_exists_iff (n + 1)).mpr hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with hb | hb
        · rw [hb]; exact ⟨he1, rfl⟩
        · rw [hb] at hex; simp [FrozenBudget.exists] at hex
      · simp only [List.mem_singleton] at hb; rw [hb]; exact ⟨he1, rfl⟩
    obtain ⟨A, hA⟩ := V10ActivePaths.start hS (m := n + 2) (by omega) hend
      (v10RawState_prev (n + 1)) hmulti
      (by
        change (frozenAdvance s (n + 2) c b).rTele = if c = .st3 then 1 else 0
        simp [frozenAdvance, hc3, hrt, hadd1.1])
      (by
        change (frozenAdvance s (n + 2) c b).inOneX = 0
        simp [frozenAdvance, frozenNextOneX, hc3])
      (fun _ => hc3)
    refine .active ∅ ?_ A (fun _ h => absurd h (Finset.notMem_empty _)) (by omega)
      (fun _ h => absurd h (Finset.notMem_empty _))
    have hrc' : (v10RawState C r (n + 1)).rClosed = 0 := by
      change (frozenAdvance s (n + 2) c b).rClosed = 0
      simp [frozenAdvance, hc3, hrc]
    simpa [hrc'] using (ConcCredit.empty (C := C) (r := r))

/-- Unconditional left-localized accounting for any `leftBusy = false` prefix (with or without `.st3`). -/
theorem v10_raw_leftFree_accounting (hS : CleanStrip C r) (n : ℕ)
    (hend : n + 3 ≤ intLen C r) (hnb : (v10RawState C r n).leftBusy = false) :
    (v10RawState C r n).total = 0 ∨ V10PathAccountingGe2 C r (n + 1) (v10RawState C r n) := by
  induction n with
  | zero =>
    have hst2 : v10ColState C r 1 = .st2 := by simpa [v10RawState, frozenInit] using hnb
    left; simp [v10RawState, frozenInit, FrozenState.total, runDefect, V10ColState.is3, hst2]
  | succ n ih =>
    have hnb0 := frozenBranch_busy_mono (v10RawBranch_spec hS hend).1 hnb
    rcases ih (by omega) hnb0 with hz | hA
    · by_cases hz' : (v10RawState C r (n + 1)).total = 0
      · exact Or.inl hz'
      · exact Or.inr (v10_raw_first_defect_ge2 hS hend hz (by omega) hnb)
    · right
      have hn1 : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        have hst2 : v10ColState C r 1 = .st2 := by simpa [v10RawState, frozenInit] using hnb0
        cases hA with
        | idle _ _ _ _ _ _ hcur _ _ _ _ =>
          simp [v10RawState, frozenInit, frozenMulti, hst2] at hcur
        | active _ _ A _ halo _ =>
          have := A.hlo; have := A.hlast; omega
      exact v10_raw_accountingGe2_run hS hn1 (by omega) hend hA

/-- Unconditional localized interior credit for ANY clean strip and ANY `s.total ∈ {0, 1, 2, 3, ...}`
(with or without `.st3`), avoiding both active free flanks. -/
theorem v10_raw_interior_credit (hS : CleanStrip C r) (hD : 3 ≤ intLen C r) :
    let s := v10RawState C r (intLen C r - 3)
    let L := if s.leftFree (intLen C r - 2) then 2 else 0
    let R := if s.rightFree (intLen C r - 2) then intLen C r - 3 else intLen C r - 1
    IntCreditV9 C r L (R - L) ((s.total : ℝ) * (300 * ddeg)) := by
  dsimp only
  set s := v10RawState C r (intLen C r - 3)
  by_cases hz : s.total = 0
  · rw [hz, Nat.cast_zero, zero_mul]
    exact (IntCreditV9.none _).widen le_rfl (by omega)
  have hsupport : ∀ n, n + 3 ≤ intLen C r →
      (v10RawState C r n).total = s.total →
      (s.leftFree (intLen C r - 2) = true → (v10RawState C r n).leftBusy = false) →
      ∃ S : Finset (Fin (intLen C r - 1)),
        ConcCredit C r S ((s.total : ℝ) * (300 * ddeg)) ∧
        ∀ j ∈ S, (s.leftFree (intLen C r - 2) = true → 2 ≤ j.val) ∧ j.val < n + 2 := by
    intro n hn ht hlf_b
    by_cases hlf : s.leftFree (intLen C r - 2) = true
    · rcases v10_raw_leftFree_accounting hS n hn (hlf_b hlf) with h0 | hA
      · omega
      · obtain ⟨S, hc, hs⟩ := hA.totalCredit_support hS (by omega)
        rw [ht] at hc
        exact ⟨S, hc, fun j hj => ⟨fun _ => (hs j hj).1, (hs j hj).2⟩⟩
    · obtain ⟨S, hc, hs⟩ := (v10_raw_path_accounting hS n hn).totalCredit_support hS (by omega)
      rw [ht] at hc
      exact ⟨S, hc, fun j hj => ⟨fun h => (hlf h).elim, hs j hj⟩⟩
  by_cases hrf : s.rightFree (intLen C r - 2) = true
  · have hage : 2 ≤ s.age := by
      have h := hrf
      simp only [FrozenState.rightFree, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, hz, false_or] at h
      exact h.2
    obtain ⟨hn2, hlag, _⟩ := v10RawState_age_ge_two_lag hS (n := intLen C r - 3) (by omega) hage
    obtain ⟨S, hc, hs⟩ := hsupport (intLen C r - 5) (by omega)
      (by simpa only [show intLen C r - 3 - 2 = intLen C r - 5 by omega] using hlag)
      (fun hlf => v10RawState_leftBusy_mono hS (n₁ := intLen C r - 5) (n₂ := intLen C r - 3)
        (by omega) (by omega)
        (by simp only [FrozenState.leftFree, Bool.and_eq_true, Bool.not_eq_true'] at hlf; exact hlf.2))
    refine ⟨S, ?_, hc⟩
    intro j hj
    apply mem_win.mpr
    obtain ⟨hlo, hhi⟩ := hs j hj
    rw [ite_eq_left hrf]
    by_cases hlf : s.leftFree (intLen C r - 2) = true
    · rw [ite_eq_left hlf]; exact ⟨hlo hlf, by omega⟩
    · rw [ite_eq_right hlf]; exact ⟨Nat.zero_le _, by omega⟩
  · obtain ⟨S, hc, hs⟩ := hsupport (intLen C r - 3) (by omega) rfl
      (fun hlf => by simp only [FrozenState.leftFree, Bool.and_eq_true, Bool.not_eq_true'] at hlf; exact hlf.2)
    refine ⟨S, ?_, hc⟩
    intro j hj
    apply mem_win.mpr
    obtain ⟨hlo, hhi⟩ := hs j hj
    rw [ite_eq_right hrf]
    by_cases hlf : s.leftFree (intLen C r - 2) = true
    · rw [ite_eq_left hlf]; exact ⟨hlo hlf, by omega⟩
    · rw [ite_eq_right hlf]; exact ⟨Nat.zero_le _, by omega⟩

/-! ### Half-vertex weighted concavity certificates for `S3_hi_FF_1tau` (`353`, `354`, `355`) -/

/-- Weighted concavity sum with vertex weights `≤ 1` is bounded by `cleanConc`. -/
theorem weighted_conc_sum_le (hS : CleanStrip C r) (w : Fin (intLen C r - 1) → ℝ)
    (hw : ∀ j, w j ≤ 1) :
    ∑ j : Fin (intLen C r - 1), w j * intConc C r j.val ≤ cleanConc C r := by
  have huniv : cleanSet C r = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun j =>
      mem_cleanSet.mpr ((deg4TriTri_iff_cleanAt j).mpr (cleanAt_of_cleanStrip hS (by omega)))
  rw [cleanConc, huniv]
  apply Finset.sum_le_sum
  intro j _
  have hc0 : 0 ≤ intConc C r j.val := cleanAt_conc_nonneg (cleanAt_of_cleanStrip hS (by omega))
  nlinarith [hw j]

/-- Half-vertex concavity of an in-interval free pair: `300 * ddeg ≤ τ_m/2 + τ_{m+1} + τ_{m+2}/2`. -/
theorem freePair_half_ge {m : ℕ} (h : FreePairAt C r m) :
    (300 : ℝ) * ddeg ≤ intConc C r m / 2 + intConc C r (m + 1) + intConc C r (m + 2) / 2 := by
  have hb := (freePair_conc_ge h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).2
  rw [pi_div_six_eq_ddeg] at hb
  linarith

/-- Half-vertex `L1TauAt` flank realization with `inner = τ_2 + τ_3 / 2`. -/
theorem lFlankOKV9_oneTau_half (hL : L1TauAt C r) :
    LFlankOKV9 C r (.oneTau 335)
      (expo (intConc C r 0 + intConc C r 1 + intConc C r 2 + intConc C r 3 / 2) 335)
      (apexUpper C r 0) := by
  refine ⟨intConc C r 1, intConc C r 2 + intConc C r 3 / 2, lFreeAt_lExt hL.1, ?_, ?_⟩
  · have hb := (freePair_conc_ge hL.2.1 hL.2.2.1 hL.2.2.2.1 hL.2.2.2.2.1 hL.2.2.2.2.2.1
      hL.2.2.2.2.2.2).2
    linarith
  · have h := le_expo (intConc C r 0 + intConc C r 1 + intConc C r 2 + intConc C r 3 / 2) 335
    push_cast at h ⊢; linarith

/-- Half-vertex `R1TauAt` flank realization with `inner = τ_k / 2 + τ_{k+1}`. -/
theorem rFlankOKV9_oneTau_half {k : ℕ} (hR : R1TauAt C r k) :
    RFlankOKV9 C r (.oneTau 335)
      (expo (intConc C r k / 2 + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3)) 335)
      (apexUpper C r (k + 2)) := by
  refine ⟨k + 2, intConc C r (k + 2), intConc C r k / 2 + intConc C r (k + 1),
    rFreeAt_rExt hR.2, ?_, ?_⟩
  · have hb := (freePair_conc_ge hR.1.1 hR.1.2.1 hR.1.2.2.1 hR.1.2.2.2.1 hR.1.2.2.2.2.1
      hR.1.2.2.2.2.2).2
    linarith
  · have h := le_expo (intConc C r k / 2 + intConc C r (k + 1) + intConc C r (k + 2) +
      intConc C r (k + 3)) 335
    push_cast at h ⊢; linarith

/-- Half-vertex weight sum of one free pair at `m` (`m + 3 ≤ D - 1`). -/
private theorem sum_half_weight (m : ℕ) (hle : m + 3 ≤ intLen C r - 1) :
    ∑ j : Fin (intLen C r - 1),
      (if j.val = m then (1 / 2 : ℝ) else if j.val = m + 1 then 1 else if j.val = m + 2 then 1 / 2 else 0) *
      intConc C r j.val =
      intConc C r m / 2 + intConc C r (m + 1) + intConc C r (m + 2) / 2 := by
  classical
  let j0 : Fin (intLen C r - 1) := ⟨m, by omega⟩
  let j1 : Fin (intLen C r - 1) := ⟨m + 1, by omega⟩
  let j2 : Fin (intLen C r - 1) := ⟨m + 2, by omega⟩
  have hsub : ∀ j : Fin (intLen C r - 1), j ∉ ({j0, j1, j2} : Finset _) →
      (if j.val = m then (1 / 2 : ℝ) else if j.val = m + 1 then 1 else if j.val = m + 2 then 1 / 2 else 0) *
      intConc C r j.val = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, j0, j1, j2] at hj
    simp [hj.1, hj.2.1, hj.2.2]
  rw [← Finset.sum_subset (Finset.subset_univ {j0, j1, j2}) (fun j _ hj => hsub j hj)]
  have h01 : j0 ∉ ({j1, j2} : Finset _) := by simp [Fin.ext_iff, j0, j1, j2]
  have h12 : j1 ≠ j2 := by simp [Fin.ext_iff, j1, j2]
  rw [Finset.sum_insert h01, Finset.sum_pair h12]
  simp only [j0, j1, j2, ↓reduceIte, show m + 1 ≠ m by omega, show m + 2 ≠ m by omega,
    show m + 2 ≠ m + 1 by omega]
  ring

/-- `S3_hi_FF_L1tau` (`353`) certificate for any three `|2` pairs with `m₁ = 1, 3 ≤ m₂, m₂ + 2 ≤ m₃`. -/
theorem s3_hi_L1tau_half_cert (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
    (hL : L1TauAt C r) {m₂ m₃ : ℕ} (h2 : FreePairAt C r m₂) (h3 : FreePairAt C r m₃)
    (hm2 : 3 ≤ m₂) (h23 : m₂ + 2 ≤ m₃) (hm3 : m₃ + 3 ≤ intLen C r - 1) :
    ∃ sL : ℝ, V9Cert C r (-300) (.oneTau 335) .none sL 0 (apexUpper C r 0) ∅ := by
  let eL := intConc C r 0 + intConc C r 1 + intConc C r 2 + intConc C r 3 / 2
  refine ⟨expo eL 335, ⟨expo_nonneg _ _, le_rfl, ?_⟩, lFlankOKV9_oneTau_half hL, trivial⟩
  let wL : Fin (intLen C r - 1) → ℝ := fun j =>
    if j.val = 0 ∨ j.val = 1 ∨ j.val = 2 then 1 else if j.val = 3 then 1 / 2 else 0
  let w2 : Fin (intLen C r - 1) → ℝ := fun j =>
    if j.val = m₂ then 1 / 2 else if j.val = m₂ + 1 then 1 else if j.val = m₂ + 2 then 1 / 2 else 0
  let w3 : Fin (intLen C r - 1) → ℝ := fun j =>
    if j.val = m₃ then 1 / 2 else if j.val = m₃ + 1 then 1 else if j.val = m₃ + 2 then 1 / 2 else 0
  have hsum_le := weighted_conc_sum_le hS (fun j => wL j + w2 j + w3 j) (fun j => by
    dsimp only [wL, w2, w3]; split_ifs <;> first | omega | norm_num)
  have hsumL : ∑ j : Fin (intLen C r - 1), wL j * intConc C r j.val = eL := by
    classical
    let j0 : Fin (intLen C r - 1) := ⟨0, by omega⟩
    let j1 : Fin (intLen C r - 1) := ⟨1, by omega⟩
    let j2 : Fin (intLen C r - 1) := ⟨2, by omega⟩
    let j3 : Fin (intLen C r - 1) := ⟨3, by omega⟩
    have hsub : ∀ j : Fin (intLen C r - 1), j ∉ ({j0, j1, j2, j3} : Finset _) →
        wL j * intConc C r j.val = 0 := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, j0, j1, j2, j3] at hj
      simp [wL, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]
    rw [← Finset.sum_subset (Finset.subset_univ {j0, j1, j2, j3}) (fun j _ hj => hsub j hj)]
    rw [Finset.sum_insert (by simp [Fin.ext_iff, j0, j1, j2, j3]),
        Finset.sum_insert (by simp [Fin.ext_iff, j1, j2, j3]),
        Finset.sum_pair (by simp [Fin.ext_iff, j2, j3])]
    simp only [wL, j0, j1, j2, j3, true_or, or_true, ↓reduceIte,
      show ¬ (3 = 0 ∨ 3 = 1 ∨ 3 = 2) by omega]
    dsimp only [eL]; ring
  have hsum2 := sum_half_weight (C := C) (r := r) m₂ (by omega)
  have hsum3 := sum_half_weight (C := C) (r := r) m₃ hm3
  have hsplit : ∑ j : Fin (intLen C r - 1), (wL j + w2 j + w3 j) * intConc C r j.val =
      eL + (intConc C r m₂ / 2 + intConc C r (m₂ + 1) + intConc C r (m₂ + 2) / 2) +
        (intConc C r m₃ / 2 + intConc C r (m₃ + 1) + intConc C r (m₃ + 2) / 2) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hsumL, hsum2, hsum3]
  have heL_ge : (300 : ℝ) * ddeg ≤ eL := by
    have h1 := freePair_half_ge hL.2
    have h0 := cleanAt_conc_nonneg hL.1.1
    have h1' := cleanAt_conc_nonneg hL.1.2.1
    dsimp only [eL]; linarith
  have hexpo_le : expo eL 335 ≤ eL - 300 * ddeg :=
    max_le (by linarith) (by have := ddeg_pos; push_cast; linarith)
  have hclean := cleanStrip_cleanConc_eq (cleanStrip_family hS (by omega))
  have hpi := pi_div_three_eq_ddeg
  have hb2 := freePair_half_ge h2
  have hb3 := freePair_half_ge h3
  unfold intTEff at hclean
  push_cast
  linarith

/-- `S3_hi_FF_R1tau` (`354`) certificate for any three `|2` pairs with `m₁ + 2 ≤ m₂, m₂ + 2 ≤ D - 5`. -/
theorem s3_hi_R1tau_half_cert (hS : CleanStrip C r) (hD : 5 ≤ intLen C r)
    {m₁ m₂ : ℕ} (h1 : FreePairAt C r m₁) (h2 : FreePairAt C r m₂)
    (hR : R1TauAt C r (intLen C r - 5))
    (h12 : m₁ + 2 ≤ m₂) (h23 : m₂ + 2 ≤ intLen C r - 5) :
    ∃ sR : ℝ, V9Cert C r (-300) .none (.oneTau 335) 0 sR ∅ (apexUpper C r (intLen C r - 3)) := by
  set k := intLen C r - 5
  let eR := intConc C r k / 2 + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3)
  refine ⟨expo eR 335, ⟨le_rfl, expo_nonneg _ _, ?_⟩, trivial, ?_⟩
  · let w1 : Fin (intLen C r - 1) → ℝ := fun j =>
      if j.val = m₁ then 1 / 2 else if j.val = m₁ + 1 then 1 else if j.val = m₁ + 2 then 1 / 2 else 0
    let w2 : Fin (intLen C r - 1) → ℝ := fun j =>
      if j.val = m₂ then 1 / 2 else if j.val = m₂ + 1 then 1 else if j.val = m₂ + 2 then 1 / 2 else 0
    let wR : Fin (intLen C r - 1) → ℝ := fun j =>
      if j.val = k then 1 / 2 else if j.val = k + 1 ∨ j.val = k + 2 ∨ j.val = k + 3 then 1 else 0
    have hsum_le := weighted_conc_sum_le hS (fun j => w1 j + w2 j + wR j) (fun j => by
      dsimp only [w1, w2, wR]; split_ifs <;> first | omega | norm_num)
    have hsumR : ∑ j : Fin (intLen C r - 1), wR j * intConc C r j.val = eR := by
      classical
      let j0 : Fin (intLen C r - 1) := ⟨k, by omega⟩
      let j1 : Fin (intLen C r - 1) := ⟨k + 1, by omega⟩
      let j2 : Fin (intLen C r - 1) := ⟨k + 2, by omega⟩
      let j3 : Fin (intLen C r - 1) := ⟨k + 3, by omega⟩
      have hsub : ∀ j : Fin (intLen C r - 1), j ∉ ({j0, j1, j2, j3} : Finset _) →
          wR j * intConc C r j.val = 0 := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, j0, j1, j2, j3] at hj
        simp [wR, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]
      rw [← Finset.sum_subset (Finset.subset_univ {j0, j1, j2, j3}) (fun j _ hj => hsub j hj)]
      rw [Finset.sum_insert (by simp [Fin.ext_iff, j0, j1, j2, j3]),
          Finset.sum_insert (by simp [Fin.ext_iff, j1, j2, j3]),
          Finset.sum_pair (by simp [Fin.ext_iff, j2, j3])]
      simp only [wR, j0, j1, j2, j3, ↓reduceIte, show k + 1 ≠ k by omega, show k + 2 ≠ k by omega,
        show k + 3 ≠ k by omega, true_or, or_true]
      dsimp only [eR]; ring
    have hsum1 := sum_half_weight (C := C) (r := r) m₁ (by omega)
    have hsum2 := sum_half_weight (C := C) (r := r) m₂ (by omega)
    have hsplit : ∑ j : Fin (intLen C r - 1), (w1 j + w2 j + wR j) * intConc C r j.val =
        (intConc C r m₁ / 2 + intConc C r (m₁ + 1) + intConc C r (m₁ + 2) / 2) +
        (intConc C r m₂ / 2 + intConc C r (m₂ + 1) + intConc C r (m₂ + 2) / 2) + eR := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hsum1, hsum2, hsumR]
    have heR_ge : (300 : ℝ) * ddeg ≤ eR := by
      have h3 := freePair_half_ge hR.1
      have h2' := cleanAt_conc_nonneg hR.2.2.1
      have h3' := cleanAt_conc_nonneg hR.2.2.2.1
      dsimp only [eR]; linarith
    have hexpo_le : expo eR 335 ≤ eR - 300 * ddeg :=
      max_le (by linarith) (by have := ddeg_pos; push_cast; linarith)
    have hclean := cleanStrip_cleanConc_eq (cleanStrip_family hS (by omega))
    have hpi := pi_div_three_eq_ddeg
    have hb1 := freePair_half_ge h1
    have hb2 := freePair_half_ge h2
    unfold intTEff at hclean
    push_cast
    linarith
  · have hU : apexUpper C r (k + 2) = apexUpper C r (intLen C r - 3) := by congr 1; omega
    rw [← hU]; exact rFlankOKV9_oneTau_half hR

/-- `S3_hi_FF_LR1tau` (`355`) certificate for any three `|2` pairs with `m₁ = 1, 3 ≤ m₂, m₂ + 2 ≤ D - 5`. -/
theorem s3_hi_LR1tau_half_cert (hS : CleanStrip C r) (hD : 5 ≤ intLen C r)
    (hL : L1TauAt C r) {m₂ : ℕ} (h2 : FreePairAt C r m₂)
    (hR : R1TauAt C r (intLen C r - 5))
    (hm2 : 3 ≤ m₂) (h23 : m₂ + 2 ≤ intLen C r - 5) :
    ∃ sL sR : ℝ, V9Cert C r (-300) (.oneTau 335) (.oneTau 335) sL sR
      (apexUpper C r 0) (apexUpper C r (intLen C r - 3)) := by
  set k := intLen C r - 5
  let eL := intConc C r 0 + intConc C r 1 + intConc C r 2 + intConc C r 3 / 2
  let eR := intConc C r k / 2 + intConc C r (k + 1) + intConc C r (k + 2) + intConc C r (k + 3)
  refine ⟨expo eL 335, expo eR 335, ⟨expo_nonneg _ _, expo_nonneg _ _, ?_⟩,
    lFlankOKV9_oneTau_half hL, ?_⟩
  · let wL : Fin (intLen C r - 1) → ℝ := fun j =>
      if j.val = 0 ∨ j.val = 1 ∨ j.val = 2 then 1 else if j.val = 3 then 1 / 2 else 0
    let w2 : Fin (intLen C r - 1) → ℝ := fun j =>
      if j.val = m₂ then 1 / 2 else if j.val = m₂ + 1 then 1 else if j.val = m₂ + 2 then 1 / 2 else 0
    let wR : Fin (intLen C r - 1) → ℝ := fun j =>
      if j.val = k then 1 / 2 else if j.val = k + 1 ∨ j.val = k + 2 ∨ j.val = k + 3 then 1 else 0
    have hsum_le := weighted_conc_sum_le hS (fun j => wL j + w2 j + wR j) (fun j => by
      dsimp only [wL, w2, wR]; split_ifs <;> first | omega | norm_num)
    have hsumL : ∑ j : Fin (intLen C r - 1), wL j * intConc C r j.val = eL := by
      classical
      let j0 : Fin (intLen C r - 1) := ⟨0, by omega⟩
      let j1 : Fin (intLen C r - 1) := ⟨1, by omega⟩
      let j2 : Fin (intLen C r - 1) := ⟨2, by omega⟩
      let j3 : Fin (intLen C r - 1) := ⟨3, by omega⟩
      have hsub : ∀ j : Fin (intLen C r - 1), j ∉ ({j0, j1, j2, j3} : Finset _) →
          wL j * intConc C r j.val = 0 := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, j0, j1, j2, j3] at hj
        simp [wL, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]
      rw [← Finset.sum_subset (Finset.subset_univ {j0, j1, j2, j3}) (fun j _ hj => hsub j hj)]
      rw [Finset.sum_insert (by simp [Fin.ext_iff, j0, j1, j2, j3]),
          Finset.sum_insert (by simp [Fin.ext_iff, j1, j2, j3]),
          Finset.sum_pair (by simp [Fin.ext_iff, j2, j3])]
      simp only [wL, j0, j1, j2, j3, true_or, or_true, ↓reduceIte,
        show ¬ (3 = 0 ∨ 3 = 1 ∨ 3 = 2) by omega]
      dsimp only [eL]; ring
    have hsumR : ∑ j : Fin (intLen C r - 1), wR j * intConc C r j.val = eR := by
      classical
      let j0 : Fin (intLen C r - 1) := ⟨k, by omega⟩
      let j1 : Fin (intLen C r - 1) := ⟨k + 1, by omega⟩
      let j2 : Fin (intLen C r - 1) := ⟨k + 2, by omega⟩
      let j3 : Fin (intLen C r - 1) := ⟨k + 3, by omega⟩
      have hsub : ∀ j : Fin (intLen C r - 1), j ∉ ({j0, j1, j2, j3} : Finset _) →
          wR j * intConc C r j.val = 0 := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, j0, j1, j2, j3] at hj
        simp [wR, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]
      rw [← Finset.sum_subset (Finset.subset_univ {j0, j1, j2, j3}) (fun j _ hj => hsub j hj)]
      rw [Finset.sum_insert (by simp [Fin.ext_iff, j0, j1, j2, j3]),
          Finset.sum_insert (by simp [Fin.ext_iff, j1, j2, j3]),
          Finset.sum_pair (by simp [Fin.ext_iff, j2, j3])]
      simp only [wR, j0, j1, j2, j3, ↓reduceIte, show k + 1 ≠ k by omega, show k + 2 ≠ k by omega,
        show k + 3 ≠ k by omega, true_or, or_true]
      dsimp only [eR]; ring
    have hsum2 := sum_half_weight (C := C) (r := r) m₂ (by omega)
    have hsplit : ∑ j : Fin (intLen C r - 1), (wL j + w2 j + wR j) * intConc C r j.val =
        eL + (intConc C r m₂ / 2 + intConc C r (m₂ + 1) + intConc C r (m₂ + 2) / 2) + eR := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hsumL, hsum2, hsumR]
    have heL_ge : (300 : ℝ) * ddeg ≤ eL := by
      have h1 := freePair_half_ge hL.2
      have h0 := cleanAt_conc_nonneg hL.1.1
      have h1' := cleanAt_conc_nonneg hL.1.2.1
      dsimp only [eL]; linarith
    have heR_ge : (300 : ℝ) * ddeg ≤ eR := by
      have h3 := freePair_half_ge hR.1
      have h2' := cleanAt_conc_nonneg hR.2.2.1
      have h3' := cleanAt_conc_nonneg hR.2.2.2.1
      dsimp only [eR]; linarith
    have hexpoL : expo eL 335 ≤ eL - 300 * ddeg :=
      max_le (by linarith) (by have := ddeg_pos; push_cast; linarith)
    have hexpoR : expo eR 335 ≤ eR - 300 * ddeg :=
      max_le (by linarith) (by have := ddeg_pos; push_cast; linarith)
    have hclean := cleanStrip_cleanConc_eq (cleanStrip_family hS (by omega))
    have hpi := pi_div_three_eq_ddeg
    have hb2 := freePair_half_ge h2
    unfold intTEff at hclean
    push_cast
    linarith
  · have hU : apexUpper C r (k + 2) = apexUpper C r (intLen C r - 3) := by congr 1; omega
    rw [← hU]; exact rFlankOKV9_oneTau_half hR

/-! ### Exact `|2` (`FreePairAt`) step predicate and trace bridges for `clean_h1`, `ch2A`, `S3_hi_FF_1tau` -/

/-- Predicate that raw step `k` (`col = k + 1 → k + 2`) is an unmerged `|2` (`FreePairAt C r k`). -/
def IsPipe2Step (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (k : ℕ) : Prop :=
  v10ColState C r (k + 1) = .st2 ∧ v10ColState C r (k + 2) = .st2 ∧
    (v10RawBranch C r k).budget = .absent ∧ (v10RawState C r k).inOneX = 0

theorem IsPipe2Step.freePairAt (hS : CleanStrip C r) {k : ℕ}
    (hend : k + 4 ≤ intLen C r) (h : IsPipe2Step C r k) :
    FreePairAt C r k := by
  obtain ⟨h1, h2, hbud, _⟩ := h
  have hnm : ¬ MergedAt C r (k + 1) := by
    intro hm
    have he := (v10RouteAt_exists_iff (k + 1)).mpr hm
    have hbr := congrArg V10Route.budget (v10RawBranch_spec hS hend).2
    change (v10RawBranch C r k).budget = _ at hbr
    rw [hbud] at hbr
    rw [← hbr] at he; simp [FrozenBudget.exists] at he
  simpa only [Nat.add_sub_cancel] using
    freePairAt_of_st2_not_merged hS (by omega : 1 ≤ k + 1) (by omega) h1 h2 hnm

theorem IsPipe2Step.age_zero (hS : CleanStrip C r) {k : ℕ}
    (hend : k + 4 ≤ intLen C r) (h : IsPipe2Step C r k) :
    (v10RawState C r (k + 1)).age = 0 ∧
      ((v10RawState C r (k + 1)).leftBusy = false → 2 ≤ k) := by
  obtain ⟨h1, h2, hbud, hx0⟩ := h
  have hb := (v10RawBranch_spec hS hend).1
  have hp : (v10RawState C r k).prev = .st2 := (v10RawState_prev k).trans h1
  have he0 : (frozenEntry (v10RawState C r k) (k + 2) .st2).add = 0 := by
    unfold frozenEntry; simp [hx0, hp]
  unfold frozenBranches at hb; dsimp only at hb
  rw [h2, hp] at hb
  simp only [reduceCtorEq, ite_false, ite_true, and_self, he0, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  rcases hb with hEq | hEq | hEq
  · have := congrArg FrozenBranch.budget hEq; rw [hbud] at this; cases this
  · constructor
    · change (v10RawBranch C r k).age = 0; rw [hEq]
    · intro hnb
      change (v10RawBranch C r k).busy = false at hnb
      rw [hEq] at hnb
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnb
      omega
  · have := congrArg FrozenBranch.budget hEq; rw [hbud] at this; cases this

theorem IsPipe2Step.l1TauAt (hS : CleanStrip C r) (hD : 5 ≤ intLen C r)
    (hp2 : IsPipe2Step C r 1) (h1 : v10ColState C r 1 = .st2) :
    L1TauAt C r :=
  ⟨lFreeAt_of_st2 hS (by omega) h1, hp2.freePairAt hS (by omega)⟩

theorem IsPipe2Step.r1TauAt (hS : CleanStrip C r) (hD : 5 ≤ intLen C r)
    (hp2 : IsPipe2Step C r (intLen C r - 5))
    (hlast : v10ColState C r (intLen C r - 2) = .st2) :
    R1TauAt C r (intLen C r - 5) := by
  refine ⟨hp2.freePairAt hS (by omega), ?_⟩
  have hr := rFreeAt_of_st2 hS (n := intLen C r - 3) (by omega)
    (by simpa only [show intLen C r - 3 + 1 = intLen C r - 2 by omega] using hlast)
  simpa only [show intLen C r - 5 + 2 = intLen C r - 3 by omega] using hr

/-- Existence of a jump step `k` where `v10RawState` crosses from `< t` to `≥ t`. -/
theorem v10_exists_total_jump (_hS : CleanStrip C r) {n t : ℕ}
    (hend : n + 3 ≤ intLen C r) (h0 : (v10RawState C r 0).total < t)
    (hn : t ≤ (v10RawState C r n).total) :
    ∃ k, k < n ∧ (v10RawState C r k).total < t ∧ t ≤ (v10RawState C r (k + 1)).total := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : t ≤ (v10RawState C r m).total
    · obtain ⟨k, hkm, h1, h2⟩ := ih (by omega) hm
      exact ⟨k, by omega, h1, h2⟩
    · exact ⟨m, Nat.lt_succ_self _, by omega, hn⟩

/-- Canonical `clean_h1` (`s.total = 1`) trace classification predicate matching `v10_sound_model.py`. -/
def V10H1Pipe2 (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (k₀ : ℕ) : Prop :=
  k₀ + 4 ≤ intLen C r ∧ (v10RawState C r k₀).total = 0 ∧
    (v10RawState C r (k₀ + 1)).total = 1 ∧ IsPipe2Step C r k₀

/-- Canonical `ch2A` disjoint-two-free-pair (`d2b`) predicate matching `v10_sound_model.py`. -/
def V10Ch2AD2b (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (k₁ k₂ : ℕ) : Prop :=
  k₁ + 3 ≤ k₂ ∧ k₂ + 4 ≤ intLen C r ∧
    (v10RawState C r k₁).total = 0 ∧ (v10RawState C r (k₁ + 1)).total = 1 ∧
    (v10RawState C r k₂).total = 1 ∧ (v10RawState C r (k₂ + 1)).total = 2 ∧
    IsPipe2Step C r k₁ ∧ IsPipe2Step C r k₂

/-- Canonical `S3_hi_FF_1tau` (`nc = 1`) predicate matching `v10_sound_model.py`. -/
def V10S3Pipe2Triple (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (k₁ k₂ k₃ : ℕ) : Prop :=
  k₁ + 2 ≤ k₂ ∧ k₂ + 2 ≤ k₃ ∧ k₃ + 4 ≤ intLen C r ∧
    (v10RawState C r k₁).total = 0 ∧ (v10RawState C r (k₁ + 1)).total = 1 ∧
    (v10RawState C r k₂).total = 1 ∧ (v10RawState C r (k₂ + 1)).total = 2 ∧
    (v10RawState C r k₃).total = 2 ∧ (v10RawState C r (k₃ + 1)).total = 3 ∧
    IsPipe2Step C r k₁ ∧ IsPipe2Step C r k₂ ∧ IsPipe2Step C r k₃

/-! ## Section D: Unified Shifted & Corner-Gap Sub-Strip Engine (`SubStripCtx`) -/

/-- Pure Euclidean separation lemma for a non-triangular corner: two unit neighbors
`wA = pA + uVec (θ + ba)` and `wB = pB + uVec (θ + π - bb)` of a unit edge `pB - pA = uVec θ`
with `ba, bb ≥ π / 3` and `dist wA wB ≥ 1` satisfy `π ≤ ba + bb`. -/
private theorem mnti_base_angle_sum_ge_pi {pA pB wA wB : Plane} {θ ba bb : ℝ}
    (he : pB - pA = uVec θ)
    (hwa : wA = pA + uVec (θ + ba)) (hwb : wB = pB + uVec (θ + Real.pi - bb))
    (ha : Real.pi / 3 ≤ ba) (hb : Real.pi / 3 ≤ bb) (hd : 1 ≤ dist wA wB) :
    Real.pi ≤ ba + bb := by
  by_contra hlt
  push Not at hlt
  have hpi := Real.pi_pos
  have hdiff : wB - wA = rotVec θ (uVec 0 + uVec (Real.pi - bb) - uVec ba) := by
    have hp : pB = pA + uVec θ := eq_add_of_sub_eq' he
    rw [hwb, hwa, hp, show θ + Real.pi - bb = θ + (Real.pi - bb) by ring]
    simp only [rotVec_sub, rotVec_add, rotVec_uVec, add_zero]
    abel
  have hsq : dist wA wB ^ 2 = 3 - 2 * (Real.cos ba + Real.cos bb) + 2 * Real.cos (ba + bb) := by
    have htr : dist wA wB = dist (0 : Plane) (uVec 0 + uVec (Real.pi - bb) - uVec ba) := by
      have hw : wB = wA + rotVec θ (uVec 0 + uVec (Real.pi - bb) - uVec ba) := eq_add_of_sub_eq' hdiff
      conv_lhs => rw [hw]
      have := dist_translate_rotVec wA θ 0 (uVec 0 + uVec (Real.pi - bb) - uVec ba)
      simpa only [rotVec_zero, add_zero] using this
    rw [htr, plane_dist_sq]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply, uVec, Real.cos_zero, Real.sin_zero,
      Real.cos_pi_sub, Real.sin_pi_sub, zero_sub, neg_sq, Real.cos_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hca := Real.sin_sq_add_cos_sq ba
    have hcb := Real.sin_sq_add_cos_sq bb
    nlinarith
  let u := (ba + bb) / 2
  have hu_lo : Real.pi / 3 ≤ u := by dsimp [u]; linarith
  have hu_hi : u < Real.pi / 2 := by dsimp [u]; linarith
  have hcosu : 0 ≤ Real.cos u :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hd_abs : |(ba - bb) / 2| ≤ u - Real.pi / 3 := by
    rw [abs_le]; dsimp [u]; constructor <;> linarith
  have hcosd : Real.cos (u - Real.pi / 3) ≤ Real.cos ((ba - bb) / 2) := by
    rw [← Real.cos_abs ((ba - bb) / 2)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hd_abs
  have hsum_cos : Real.cos ba + Real.cos bb = 2 * Real.cos u * Real.cos ((ba - bb) / 2) := by
    have h1 := Real.cos_add u ((ba - bb) / 2)
    have h2 := Real.cos_sub u ((ba - bb) / 2)
    rw [show u + (ba - bb) / 2 = ba by dsimp [u]; ring] at h1
    rw [show u - (ba - bb) / 2 = bb by dsimp [u]; ring] at h2
    linarith
  have hprod_id : 2 * Real.cos u * Real.cos (u - Real.pi / 3) =
      Real.cos (2 * u - Real.pi / 3) + 1 / 2 := by
    have h1 := Real.cos_add u (u - Real.pi / 3)
    have h2 := Real.cos_sub u (u - Real.pi / 3)
    rw [show u + (u - Real.pi / 3) = 2 * u - Real.pi / 3 by ring] at h1
    rw [show u - (u - Real.pi / 3) = Real.pi / 3 by ring, Real.cos_pi_div_three] at h2
    linarith
  have hdiff_cos : Real.cos (2 * u) - Real.cos (2 * u - Real.pi / 3) =
      -Real.sin (2 * u - Real.pi / 6) := by
    have h1 := Real.cos_add (2 * u - Real.pi / 6) (Real.pi / 6)
    have h2 := Real.cos_sub (2 * u - Real.pi / 6) (Real.pi / 6)
    rw [show (2 * u - Real.pi / 6) + Real.pi / 6 = 2 * u by ring, Real.sin_pi_div_six] at h1
    rw [show (2 * u - Real.pi / 6) - Real.pi / 6 = 2 * u - Real.pi / 3 by ring, Real.sin_pi_div_six] at h2
    linarith
  have hsin_gt : 1 / 2 < Real.sin (2 * u - Real.pi / 6) := by
    rw [← Real.sin_pi_div_six, ← Real.sin_pi_sub (2 * u - Real.pi / 6)]
    exact Real.strictMonoOn_sin
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have h2u : ba + bb = 2 * u := by dsimp [u]; ring
  have hmul : 2 * Real.cos u * Real.cos (u - Real.pi / 3) ≤
      2 * Real.cos u * Real.cos ((ba - bb) / 2) :=
    mul_le_mul_of_nonneg_left hcosd (by linarith)
  have hdist_lt : dist wA wB ^ 2 < 1 := by
    rw [hsq, hsum_cos, h2u]; linarith
  nlinarith

/-- For every `mnti` corner, both gaps are non-negative and `π/3 + gapL + gapR ≤ τ_m + τ_{m+1}`. -/
theorem mnti_gaps_le_conc {m : ℕ} {wA wB : Plane} (d : MntiCornerData C r m wA wB) :
    0 ≤ mid5GapL C r (m + 1) wA ∧ 0 ≤ mid5GapR C r (m + 2) wB ∧
      Real.pi / 3 + mid5GapL C r (m + 1) wA + mid5GapR C r (m + 2) wB ≤
        intConc C r m + intConc C r (m + 1) := by
  obtain ⟨hwA, hAlo, _, hAhi⟩ := OuterV10Corners.mnti_data_sectorA d
  obtain ⟨hwB, hBlo, hBhi, _⟩ := OuterV10Corners.mnti_data_sectorB d
  have hgL : 0 ≤ mid5GapL C r (m + 1) wA := by rw [mid5GapL_succ]; linarith
  have hgR : 0 ≤ mid5GapR C r (m + 2) wB := by rw [mid5GapR_succ]; linarith
  refine ⟨hgL, hgR, ?_⟩
  let θ := walkAngle C (deg3Idx C r) (m + 1)
  let ba := cornerAngle C (deg3Idx C r) m wA - θ
  let bb := θ + Real.pi - cornerAngle C (deg3Idx C r) (m + 1) wB
  have hne : wA ≠ wB := by
    intro heq
    apply d.hnt
    refine (isTriEdge_iff_exists_common_nb C (intVert C r (m + 1))).mpr
      ⟨wA, (Finset.mem_filter.mp d.hA).1, (Finset.mem_filter.mp d.hA).2, ?_⟩
    rw [heq, next_intVert]
    exact (Finset.mem_filter.mp d.hB).2
  have hdist : 1 ≤ dist wA wB :=
    M.hX (Finset.mem_filter.mp d.hA).1 (Finset.mem_filter.mp d.hB).1 hne
  have hsum := mnti_base_angle_sum_ge_pi (edge_uVec_eq C (deg3Idx C r) (m + 1))
    (by rw [show θ + ba = cornerAngle C (deg3Idx C r) m wA by ring]; exact hwA)
    (by rw [show θ + Real.pi - bb = cornerAngle C (deg3Idx C r) (m + 1) wB by ring]; exact hwB)
    (by linarith) (by linarith) hdist
  have hc0 := intConc_eq_walkAngle_sub C r m
  have hc1 := intConc_eq_walkAngle_sub C r (m + 1)
  rw [mid5GapL_succ, mid5GapR_succ]
  linarith

/-- The right `mnti` corner neighbor `wB` is strictly separated from the first right merged apex. -/
theorem mnti_merged_right_sep {m : ℕ} {wA wB : Plane}
    (d : MntiCornerData C r m wA wB)
    (hclean : CleanAt C r (m + 2)) (hmerge : MergedAt C r (m + 2)) :
    1 < dist wB (mergedApex C r (m + 2)) := by
  have hpi := Real.pi_pos
  obtain ⟨hwB, hBlo, hBhi, _⟩ := OuterV10Corners.mnti_data_sectorB d
  have hang := (cleanAt_conc_le_600_of_merged hclean hmerge.1 hmerge.2).2
  rw [← pi_div_three_eq_ddeg, intConc_eq_walkAngle_sub] at hang
  let θ := fun n => walkAngle C (deg3Idx C r) n
  let γ := cornerAngle C (deg3Idx C r) (m + 1) wB
  have hq : ivQ C r (m + 2) = ivP C r (m + 2) + uVec (θ (m + 2) + Real.pi / 3) :=
    qInt_eq_add_uVec_left (edge_uVec_eq C (deg3Idx C r) (m + 2))
  have ht : mergedApex C r (m + 2) - ivQ C r (m + 2) = uVec (θ (m + 3) + Real.pi / 3) := by
    have h := qInt_eq_add_uVec_left (edge_uVec_eq C (deg3Idx C r) (m + 3))
    change ivQ C r (m + 3) = ivP C r (m + 3) + uVec (θ (m + 3) + Real.pi / 3) at h
    unfold mergedApex; rw [h]; abel
  have htne : mergedApex C r (m + 2) ≠ ivQ C r (m + 2) := by
    intro he; have h := mergedApex_dist_left C r (m + 2); rw [he, dist_self] at h; norm_num at h
  have hdist : 1 ≤ dist wB (ivQ C r (m + 2)) :=
    M.hX (Finset.mem_filter.mp d.hB).1 (ivQ_mem_X C r d.htriB) d.hneB.2.1
  refine one_lt_dist_of_dot_nonpos hdist htne ?_
  have hdiff : wB - ivQ C r (m + 2) = uVec γ - uVec (θ (m + 2) + Real.pi / 3) := by
    rw [hwB, hq]; abel
  have hdot : ∀ a b : ℝ, dot2 (uVec a) (uVec b) = Real.cos (a - b) := fun a b => by
    simp [dot2, uVec, Real.cos_sub]
  have hsub : dot2 (wB - ivQ C r (m + 2)) (mergedApex C r (m + 2) - ivQ C r (m + 2)) =
      Real.cos (γ - (θ (m + 3) + Real.pi / 3)) -
      Real.cos (θ (m + 2) + Real.pi / 3 - (θ (m + 3) + Real.pi / 3)) := by
    rw [hdiff, ht, ← hdot, ← hdot]
    simp only [dot2, PiLp.sub_apply]; ring
  rw [hsub]
  have hτ0 : 0 ≤ θ (m + 2) - θ (m + 3) := by
    have := cleanAt_conc_nonneg hclean
    rw [intConc_eq_walkAngle_sub] at this; exact this
  have hτ1 : 0 ≤ θ (m + 1) - θ (m + 2) := by
    have := intConc_eq_walkAngle_sub C r (m + 1)
    have hB0 : walkAngle C (deg3Idx C r) (m + 2) + 2 * Real.pi / 3 ≤
        walkAngle C (deg3Idx C r) (m + 1) + 2 * Real.pi / 3 := le_trans hBlo hBhi
    linarith
  have hc1 : Real.cos (γ - (θ (m + 3) + Real.pi / 3)) ≤ Real.cos (Real.pi / 3) := by
    have hlo : Real.pi / 3 ≤ γ - (θ (m + 3) + Real.pi / 3) := by dsimp [γ, θ]; linarith
    have hhi : γ - (θ (m + 3) + Real.pi / 3) ≤ 2 * Real.pi - Real.pi / 3 := by
      have hT : θ (m + 1) - θ (m + 3) ≤ 4 * Real.pi / 3 := by
        have h1 := intConc_le_two_pi_div_three C r (m + 1)
        have h2 := intConc_le_two_pi_div_three C r (m + 2)
        rw [intConc_eq_walkAngle_sub] at h1 h2; dsimp [θ]; linarith
      dsimp [γ, θ]; linarith
    by_cases hle : γ - (θ (m + 3) + Real.pi / 3) ≤ Real.pi
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hle hlo
    · rw [← Real.cos_two_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hc2 : Real.cos (Real.pi / 3) ≤
      Real.cos (θ (m + 2) + Real.pi / 3 - (θ (m + 3) + Real.pi / 3)) := by
    rw [show θ (m + 2) + Real.pi / 3 - (θ (m + 3) + Real.pi / 3) = θ (m + 2) - θ (m + 3) by ring]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hτ0 (by linarith) hang
  linarith

/-- Any clean interior merged edge `m` with `intTEff ≤ 5π/6` and `m + 3 ≤ intLen` has
`intConc C r m < π/3`. -/
theorem local_merged_conc_lt (hT : intTEff C r ≤ 5 * Real.pi / 6) {m : ℕ}
    (_hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r)
    (hc : CleanAt C r m) (ht : MergedAt C r m) :
    intConc C r m < Real.pi / 3 := by
  have hle := (cleanAt_conc_le_600_of_merged hc ht.1 ht.2).2
  rw [← pi_div_three_eq_ddeg] at hle
  rcases hle.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    obtain ⟨_, _, htc⟩ := merged_coordinates (C := C) (r := r) m
    have hdist_p : dist (ivP C r (m + 1)) (mergedApex C r m) = 1 := by
      rw [htc, heq, show walkAngle C (deg3Idx C r) m + Real.pi / 3 - Real.pi / 3 =
          walkAngle C (deg3Idx C r) m by ring]
      have hsum : uVec (walkAngle C (deg3Idx C r) m + 2 * Real.pi / 3) +
          uVec (walkAngle C (deg3Idx C r) m) =
          uVec (walkAngle C (deg3Idx C r) m + Real.pi / 3) := by
        ext c; fin_cases c <;>
          simp [uVec, Real.cos_add, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three,
            show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub] <;> ring
      rw [add_assoc (ivP C r _), hsum, dist_self_add_right, EuclideanSpace.norm_eq]
      simp [uVec, Real.cos_sq_add_sin_sq]
    have hmem : mergedApex C r m ∈ unitNbs M.X (ivP C r (m + 1)) :=
      Finset.mem_filter.mpr ⟨ht.1, hdist_p⟩
    have hnb := (OuterChordBridge.deg4_tri_tri_unitNbs C (intVert C r (m + 1)) hc.1
      (by rw [prev_intVert_succ]; exact hc.2.2) hc.2.1).2.2.2.2.2.2.2
    rw [prev_intVert_succ, next_intVert] at hnb
    rw [hnb] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · have hd2 := mergedApex_dist_right C r m
      rw [h] at hd2
      have hfp := (interval_p_q_dist_gt_one_right C r hT (j₁ := m) (j₂ := m + 1) (by omega) (by omega)).2.1
      rw [dist_comm] at hd2; exact hfp hd2
    · have hd1 := mergedApex_dist_left C r m
      rw [h] at hd1
      have hfp := (interval_p_q_dist_gt_one_left C r hT (j₁ := m) (j₂ := m + 2) (by omega) (by omega)).2.1
      exact hfp hd1
    · have hd1 := mergedApex_dist_left C r m
      rw [h, dist_self] at hd1; norm_num at hd1
    · have hd2 := mergedApex_dist_right C r m
      rw [h, dist_self] at hd2; norm_num at hd2

/-- Unified local clean sub-strip context, covering pure shifted clean strips (`A5`, `Ant`,
`m5e`, `mnte`, `ch2B` suffix) and corner-gap sub-strips (`m5i`, `mnti`) with a single engine. -/
structure SubStripCtx (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (off sz : ℕ) where
  hT : intTEff C r ≤ 5 * Real.pi / 6
  hM : off + sz + 2 ≤ intLen C r
  htri : ∀ i, i < sz → isTriEdge M.X C (intVert C r (off + i + 1))
  hclean : ∀ i, 1 ≤ i → i < sz → CleanAt C r (off + i)
  τ : Fin (sz + 1) → ℝ
  hτ_nn : ∀ i, 0 ≤ τ i
  hτ_le : ∀ i, τ i ≤ intConc C r (off + i.val)
  hτ_eq : ∀ i : Fin (sz + 1), 1 ≤ i.val → i.val < sz → τ i = intConc C r (off + i.val)
  U : Fin sz → Finset Plane
  hU_sub : ∀ i, U i ⊆ v10Upper C r (off + i.val + 1)
  hU_sector : ∀ (i : Fin sz) (w : Plane), w ∈ U i →
    ∃ α : ℝ, w = ivQ C r (off + i.val + 1) + uVec (walkAngle C (deg3Idx C r) (off + i.val + 1) + α) ∧
      0 ≤ α ∧ α ≤ Real.pi ∧
      Real.pi / 3 - τ ⟨i.val + 1, by omega⟩ ≤ α ∧ α ≤ 2 * Real.pi / 3 + τ ⟨i.val, by omega⟩
  hmerge_L : ∀ i : Fin sz, i.val + 1 < sz → MergedAt C r (off + i.val + 1) →
    mergedApex C r (off + i.val + 1) ∈ U i
  hmerge_R : ∀ i : Fin sz, (hi : i.val + 1 < sz) → MergedAt C r (off + i.val + 1) →
    mergedApex C r (off + i.val + 1) ∈ U ⟨i.val + 1, hi⟩
  hdeg6_L : ∀ i : Fin sz, i.val + 1 < sz → MergedAt C r (off + i.val + 1) →
    (unitNbs M.X (mergedApex C r (off + i.val + 1))).card = 6 →
    ∃ u ∈ U i, u ∈ unitNbs M.X (mergedApex C r (off + i.val + 1)) ∧
      u ≠ mergedApex C r (off + i.val + 1)
  hdeg6_R : ∀ i : Fin sz, (hi : i.val + 1 < sz) → MergedAt C r (off + i.val + 1) →
    (unitNbs M.X (mergedApex C r (off + i.val + 1))).card = 6 →
    ∃ v ∈ U ⟨i.val + 1, hi⟩, v ∈ unitNbs M.X (mergedApex C r (off + i.val + 1)) ∧
      v ≠ mergedApex C r (off + i.val + 1)

namespace SubStripCtx

variable {off sz : ℕ} (ctx : SubStripCtx C r off sz)
include ctx

/-- Sum of local concavities `ctx.τ` on the sub-window `[lo, lo + len)`. -/
noncomputable def subConc (lo len : ℕ) : ℝ :=
  ∑ j : Fin (sz + 1), if lo ≤ j.val ∧ j.val < lo + len then ctx.τ j else 0

lemma subConc_nonneg (lo len : ℕ) : 0 ≤ ctx.subConc lo len :=
  Finset.sum_nonneg fun j _ => by split_ifs; exact ctx.hτ_nn j; exact le_rfl

lemma subConc_mono {lo₁ len₁ lo₂ len₂ : ℕ} (hlo : lo₂ ≤ lo₁) (hhi : lo₁ + len₁ ≤ lo₂ + len₂) :
    ctx.subConc lo₁ len₁ ≤ ctx.subConc lo₂ len₂ := by
  unfold subConc
  apply Finset.sum_le_sum
  intro j _
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact ctx.hτ_nn j
  · exact le_rfl

lemma subConc_add_disjoint {lo₁ len₁ lo₂ len₂ : ℕ} (hd : lo₁ + len₁ ≤ lo₂) :
    ctx.subConc lo₁ len₁ + ctx.subConc lo₂ len₂ ≤ ctx.subConc lo₁ (lo₂ + len₂ - lo₁) := by
  unfold subConc
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  split_ifs <;> first | omega | linarith [ctx.hτ_nn j]

lemma subConc_pair {i : ℕ} (hi : i + 1 ≤ sz) :
    ctx.τ ⟨i, by omega⟩ + ctx.τ ⟨i + 1, by omega⟩ = ctx.subConc i 2 := by
  classical
  unfold subConc
  let j0 : Fin (sz + 1) := ⟨i, by omega⟩
  let j1 : Fin (sz + 1) := ⟨i + 1, by omega⟩
  have hsub : ∀ j : Fin (sz + 1), j ∉ ({j0, j1} : Finset _) →
      (if i ≤ j.val ∧ j.val < i + 2 then ctx.τ j else 0) = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, j0, j1] at hj
    split_ifs with h; omega; rfl
  rw [← Finset.sum_subset (Finset.subset_univ {j0, j1}) (fun j _ hj => hsub j hj),
      Finset.sum_pair (by simp [Fin.ext_iff, j0, j1])]
  simp only [j0, j1]
  split_ifs <;> first | omega | rfl

lemma subConc_triple {i : ℕ} (hi : i + 2 ≤ sz) :
    ctx.τ ⟨i, by omega⟩ + ctx.τ ⟨i + 1, by omega⟩ + ctx.τ ⟨i + 2, by omega⟩ = ctx.subConc i 3 := by
  classical
  unfold subConc
  let j0 : Fin (sz + 1) := ⟨i, by omega⟩
  let j1 : Fin (sz + 1) := ⟨i + 1, by omega⟩
  let j2 : Fin (sz + 1) := ⟨i + 2, by omega⟩
  have hsub : ∀ j : Fin (sz + 1), j ∉ ({j0, j1, j2} : Finset _) →
      (if i ≤ j.val ∧ j.val < i + 3 then ctx.τ j else 0) = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, j0, j1, j2] at hj
    split_ifs with h; omega; rfl
  rw [← Finset.sum_subset (Finset.subset_univ {j0, j1, j2}) (fun j _ hj => hsub j hj),
      Finset.sum_insert (by simp [Fin.ext_iff, j0, j1, j2]),
      Finset.sum_pair (by simp [Fin.ext_iff, j1, j2])]
  simp only [j0, j1, j2]
  split_ifs <;> first | omega | ring

/-- Local merged-apex external neighbors in the sub-strip. -/
noncomputable def subMergedExternal (i : Fin sz) (hi : i.val + 1 < sz) : Finset Plane :=
  unitNbs M.X (mergedApex C r (off + i.val + 1)) \
    ({ivQ C r (off + i.val + 1), ivQ C r (off + i.val + 2)} ∪
      ctx.U i ∪ ctx.U ⟨i.val + 1, hi⟩)

/-- Local 6-state column classifier for `i < sz`. -/
noncomputable def subColState (i : ℕ) : V10ColState := by
  classical
  exact
    if h : i < sz then
      let u := ctx.U ⟨i, h⟩
      if u.card = 0 then .st0
      else if u.card = 1 then
        if 1 ≤ i ∧ mergedApex C r (off + i) ∈ u then .st1L
        else if i + 1 < sz ∧ mergedApex C r (off + i + 1) ∈ u then .st1R
        else .st1X
      else if u.card = 2 then .st2
      else .st3
    else .st0

/-- Adjacent sub-strip upper sets share only the rhombus apex. -/
theorem sub_upper_shared_eq {i : Fin sz} (hi : i.val + 1 < sz) {u : Plane}
    (hu : u ∈ ctx.U i) (hv : u ∈ ctx.U ⟨i.val + 1, hi⟩) :
    u = mergedApex C r (off + i.val + 1) ∧ MergedAt C r (off + i.val + 1) := by
  have hu' := ctx.hU_sub i hu
  have hv' := ctx.hU_sub ⟨i.val + 1, hi⟩ hv
  rw [v10Upper_eq (by omega)] at hu'
  rw [v10Upper_eq (by omega)] at hv'
  have hne : u ≠ ivP C r (off + i.val + 2) := by
    intro he; exact (Finset.mem_sdiff.mp hu').2 (by simp [he])
  have he := shared_upper_eq_mergedApex C r ctx.hT (by have := ctx.hM; omega)
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu').1).2
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv').1).2 hne
  refine ⟨he, ⟨he ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu').1).1, ?_⟩⟩
  intro heq
  exact (Finset.mem_sdiff.mp hu').2 (by simp [he, heq])

theorem sub_not_merged_disjoint {i : Fin sz} (hi : i.val + 1 < sz)
    (hnm : ¬ MergedAt C r (off + i.val + 1)) :
    Disjoint (ctx.U i) (ctx.U ⟨i.val + 1, hi⟩) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact hnm (ctx.sub_upper_shared_eq hi hu hv).2

/-- Extreme upper neighbors and angles in column `i < sz`. -/
structure SubSpanAngles (i : Fin sz) where
  s : Plane
  l : Plane
  aR : ℝ
  aL : ℝ
  hs : s ∈ ctx.U i
  hl : l ∈ ctx.U i
  hs_rep : s = ivQ C r (off + i.val + 1) + uVec (walkAngle C (deg3Idx C r) (off + i.val + 1) + aR)
  hl_rep : l = ivQ C r (off + i.val + 1) + uVec (walkAngle C (deg3Idx C r) (off + i.val + 1) + aL)
  hR0 : 0 ≤ aR
  hLpi : aL ≤ Real.pi
  hR_lo : Real.pi / 3 - ctx.τ ⟨i.val + 1, by omega⟩ ≤ aR
  hL_hi : aL ≤ 2 * Real.pi / 3 + ctx.τ ⟨i.val, by omega⟩
  gap : (((ctx.U i).card - 1 : ℕ) : ℝ) * (Real.pi / 3) ≤ aL - aR

/-- Every nonempty column `U i` admits ordered extreme angles `SubSpanAngles`. -/
theorem subSpanAngles_exists (i : Fin sz) (hpos : (ctx.U i).Nonempty) :
    Nonempty (ctx.SubSpanAngles i) := by
  classical
  have hang : ∀ w ∈ ctx.U i, ∃ a : ℝ,
      w = ivQ C r (off + i.val + 1) + uVec (walkAngle C (deg3Idx C r) (off + i.val + 1) + a) ∧
      0 ≤ a ∧ a ≤ Real.pi ∧
      Real.pi / 3 - ctx.τ ⟨i.val + 1, by omega⟩ ≤ a ∧
      a ≤ 2 * Real.pi / 3 + ctx.τ ⟨i.val, by omega⟩ := ctx.hU_sector i
  choose f hf using hang
  let g : Plane → ℝ := fun w => if hw : w ∈ ctx.U i then f w hw else 0
  obtain ⟨s, hs, hsmin⟩ := Finset.exists_min_image (ctx.U i) g hpos
  obtain ⟨l, hl, hlmax⟩ := Finset.exists_max_image (ctx.U i) g hpos
  have hgs : g s = f s hs := dite_eq_left hs
  have hgl : g l = f l hl := dite_eq_left hl
  have hsep : ∀ x ∈ ctx.U i, ∀ y ∈ ctx.U i, x ≠ y → Real.pi / 3 ≤ |g x - g y| := by
    intro x hx y hy hxy
    simp only [g, dite_eq_left hx, dite_eq_left hy]
    have hxX : x ∈ M.X := apexUpper_mem_X (ctx.hU_sub i hx)
    have hyX : y ∈ M.X := apexUpper_mem_X (ctx.hU_sub i hy)
    have hd := M.hX hxX hyX hxy
    rw [(hf x hx).1, (hf y hy).1] at hd
    exact unit_angle_gap hd
  have hcard : ∀ n (S : Finset Plane), S.card = n → S ⊆ ctx.U i → S.Nonempty →
      ∃ a ∈ S, ∃ b ∈ S, (∀ x ∈ S, g a ≤ g x ∧ g x ≤ g b) ∧
        (((n - 1 : ℕ) : ℝ) * (Real.pi / 3) ≤ g b - g a) := by
    intro n
    induction n with
    | zero => intro S h0 _ hne; exact absurd h0 (Nat.ne_of_gt hne.card_pos)
    | succ k ih =>
      intro S hcard hsub hne
      obtain ⟨a, haS, hamin⟩ := Finset.exists_min_image S g hne
      by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
        refine ⟨x, Finset.mem_singleton_self x, x, Finset.mem_singleton_self x, ?_, ?_⟩
        · intro y hy; rw [Finset.mem_singleton.mp hy]; exact ⟨le_rfl, le_rfl⟩
        · simp
      · let T := S.erase a
        have hTcard : T.card = k := by rw [Finset.card_erase_of_mem haS, hcard]; omega
        have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
        have hTsub : T ⊆ ctx.U i := fun y hy => hsub (Finset.mem_of_mem_erase hy)
        obtain ⟨a', ha'T, b, hbT, hbd, hlen⟩ := ih T hTcard hTsub hTne
        have ha'S : a' ∈ S := Finset.mem_of_mem_erase ha'T
        have hbS : b ∈ S := Finset.mem_of_mem_erase hbT
        have haa' : a ≠ a' := (Finset.ne_of_mem_erase ha'T).symm
        have hgap' := hsep a (hsub haS) a' (hsub ha'S) haa'
        have hle' : g a ≤ g a' := hamin a' ha'S
        rw [abs_of_nonpos (by linarith)] at hgap'
        refine ⟨a, haS, b, hbS, ?_, ?_⟩
        · intro y hy
          refine ⟨hamin y hy, ?_⟩
          by_cases hya : y = a
          · rw [hya]; linarith [(hbd a' ha'T).2]
          · exact (hbd y (Finset.mem_erase.mpr ⟨hya, hy⟩)).2
        · have hk1 : (k + 1 - 1 : ℕ) = (k - 1) + 1 := by omega
          rw [hk1, Nat.cast_add, Nat.cast_one]; linarith
  obtain ⟨a, ha, b, hb, hbd, hlen⟩ := hcard (ctx.U i).card (ctx.U i) rfl (Finset.Subset.refl _) hpos
  have h1 := (hbd s hs).1
  have h2 := (hbd l hl).2
  have h3 := hsmin a ha
  have h4 := hlmax b hb
  exact ⟨⟨s, l, f s hs, f l hl, hs, hl, (hf s hs).1, (hf l hl).1, (hf s hs).2.1,
    (hf l hl).2.2.1, (hf s hs).2.2.2.1, (hf l hl).2.2.2.2, by rw [← hgs, ← hgl]; linarith⟩⟩

/-- Canonical chosen span on a nonempty column `i : Fin sz`. -/
noncomputable def subChosenSpan (i : Fin sz) : Option (ctx.SubSpanAngles i) := by
  classical
  exact if h : (ctx.U i).Nonempty then some (Classical.choice (ctx.subSpanAngles_exists i h)) else none

theorem subChosenSpan_exists (i : Fin sz) (h : (ctx.U i).Nonempty) :
    ∃ A, ctx.subChosenSpan i = some A :=
  ⟨Classical.choice (ctx.subSpanAngles_exists i h), by unfold subChosenSpan; exact dite_eq_left h⟩

noncomputable def subLeftPoint (i : ℕ) : Plane :=
  if h : i < sz then ((ctx.subChosenSpan ⟨i, h⟩).map SubSpanAngles.l).getD 0 else 0

noncomputable def subRightPoint (i : ℕ) : Plane :=
  if h : i < sz then ((ctx.subChosenSpan ⟨i, h⟩).map SubSpanAngles.s).getD 0 else 0

noncomputable def subAngleL (i : ℕ) : ℝ :=
  if h : i < sz then ((ctx.subChosenSpan ⟨i, h⟩).map SubSpanAngles.aL).getD 0 else 0

noncomputable def subAngleR (i : ℕ) : ℝ :=
  if h : i < sz then ((ctx.subChosenSpan ⟨i, h⟩).map SubSpanAngles.aR).getD 0 else 0

/-- Three upper neighbors in a sub-strip column force `600 * ddeg ≤ τ_i + τ_{i+1}`. -/
theorem sub_col3_conc {i : Fin sz} (h3 : 3 ≤ (ctx.U i).card) :
    (600 : ℝ) * ddeg ≤ ctx.τ ⟨i.val, by omega⟩ + ctx.τ ⟨i.val + 1, by omega⟩ := by
  obtain ⟨A, _⟩ := ctx.subChosenSpan_exists i (Finset.card_pos.mp (by omega))
  have h2 : (2 : ℝ) ≤ (((ctx.U i).card - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ (ctx.U i).card - 1)
  have hg : 2 * (Real.pi / 3) ≤ A.aL - A.aR := by
    have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ Real.pi / 3)
    linarith [A.gap]
  have hpi := pi_div_three_eq_ddeg
  linarith [A.hL_hi, A.hR_lo]

/-- Unmerged `(2, 2)` pair in a sub-strip forces `arccos (5/6) ≤ τ_i + τ_{i+1} + τ_{i+2}` and
`300 * ddeg ≤ τ_i / 2 + τ_{i+1} + τ_{i+2} / 2`. -/
theorem sub_freePair_conc {i : Fin sz} (hi : i.val + 1 < sz)
    (h2L : 2 ≤ (ctx.U i).card) (h2R : 2 ≤ (ctx.U ⟨i.val + 1, hi⟩).card)
    (hnm : ¬ MergedAt C r (off + i.val + 1)) :
    Real.arccos (5 / 6) ≤
        ctx.τ ⟨i.val, by omega⟩ + ctx.τ ⟨i.val + 1, by omega⟩ + ctx.τ ⟨i.val + 2, by omega⟩ ∧
      (300 : ℝ) * ddeg ≤
        ctx.τ ⟨i.val, by omega⟩ / 2 + ctx.τ ⟨i.val + 1, by omega⟩ + ctx.τ ⟨i.val + 2, by omega⟩ / 2 := by
  obtain ⟨A, _⟩ := ctx.subChosenSpan_exists i (Finset.card_pos.mp (by omega))
  obtain ⟨B, _⟩ := ctx.subChosenSpan_exists ⟨i.val + 1, hi⟩ (Finset.card_pos.mp (by omega))
  have hdisj := ctx.sub_not_merged_disjoint hi hnm
  have hne : A.s ≠ B.l := fun h => Finset.disjoint_left.mp hdisj A.hs (h ▸ B.hl)
  have hd : 1 ≤ dist A.s B.l :=
    M.hX (apexUpper_mem_X (ctx.hU_sub i A.hs)) (apexUpper_mem_X (ctx.hU_sub _ B.hl)) hne
  have h1L : (1 : ℝ) ≤ (((ctx.U i).card - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (ctx.U i).card - 1)
  have h1R : (1 : ℝ) ≤ (((ctx.U ⟨i.val + 1, hi⟩).card - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ (ctx.U ⟨i.val + 1, hi⟩).card - 1)
  have hgL : Real.pi / 3 ≤ A.aL - A.aR := by
    have := mul_le_mul_of_nonneg_right h1L (by positivity : (0 : ℝ) ≤ Real.pi / 3); linarith [A.gap]
  have hgR : Real.pi / 3 ≤ B.aL - B.aR := by
    have := mul_le_mul_of_nonneg_right h1R (by positivity : (0 : ℝ) ≤ Real.pi / 3); linarith [B.gap]
  have hτ0 := ctx.hτ_nn ⟨i.val, by omega⟩
  have hτ1 := ctx.hτ_nn ⟨i.val + 1, by omega⟩
  have hτ2 := ctx.hτ_nn ⟨i.val + 2, by omega⟩
  have hτ1_eq : ctx.τ ⟨i.val + 1, by omega⟩ = intConc C r (off + i.val + 1) := by
    simpa only [Nat.add_assoc] using ctx.hτ_eq ⟨i.val + 1, by omega⟩ (show 1 ≤ i.val + 1 by omega) hi
  have heL := edge_uVec_eq C (deg3Idx C r) (off + i.val + 1)
  have heR := edge_uVec_eq C (deg3Idx C r) (off + i.val + 2)
  have hθ : walkAngle C (deg3Idx C r) (off + i.val + 2) =
      walkAngle C (deg3Idx C r) (off + i.val + 1) - ctx.τ ⟨i.val + 1, by omega⟩ := by
    rw [hτ1_eq, intConc_eq_walkAngle_sub]; ring
  rw [A.hs_rep, B.hl_rep, show off + (i.val + 1) + 1 = off + i.val + 2 by omega, hθ] at hd
  rw [hθ] at heR
  have hqL : ivQ C r (off + i.val + 1) =
      qInt (C.poly.v (shiftVert C (deg3Idx C r) (off + i.val + 1)))
        (C.poly.v (shiftVert C (deg3Idx C r) (off + i.val + 2))) := rfl
  have hqR : ivQ C r (off + i.val + 2) =
      qInt (C.poly.v (shiftVert C (deg3Idx C r) (off + i.val + 2)))
        (C.poly.v (shiftVert C (deg3Idx C r) (off + i.val + 3))) := rfl
  rw [hqL, hqR] at hd
  have ha1 := outer_free_tri4_arccos heL heR hτ0 hτ1 hτ2 A.hR_lo (by linarith [A.hL_hi])
    (by linarith [B.hR_lo]) B.hL_hi hd
  have ha2 := outer_free_tri4_half heL heR hτ0 hτ1 hτ2 A.hR_lo (by linarith [A.hL_hi])
    (by linarith [B.hR_lo]) B.hL_hi hd
  rw [pi_div_six_eq_ddeg] at ha2
  exact ⟨ha1, ha2⟩

/-- Interior merged concavity in a sub-strip is `< π/3`. -/
theorem sub_merged_conc_lt {i : Fin sz} (hi : i.val + 1 < sz)
    (ht : MergedAt C r (off + i.val + 1)) :
    intConc C r (off + i.val + 1) < Real.pi / 3 :=
  local_merged_conc_lt ctx.hT (by omega) (by have := ctx.hM; omega)
    (by simpa only [Nat.add_assoc] using ctx.hclean (i.val + 1) (by omega) hi) ht

/-- Every interior sub-strip merge has at most 3 external neighbors (and at most 2 if deg 6). -/
theorem sub_mergedExternal_le_three {i : Fin sz} (hi : i.val + 1 < sz)
    (ht : MergedAt C r (off + i.val + 1)) :
    (ctx.subMergedExternal i hi).card ≤ 3 ∧
    ((unitNbs M.X (mergedApex C r (off + i.val + 1))).card = 6 →
      (ctx.subMergedExternal i hi).card ≤ 2) := by
  classical
  set m := off + i.val + 1
  set supp := ({ivQ C r m, ivQ C r (m + 1)} ∪ ctx.U i ∪ ctx.U ⟨i.val + 1, hi⟩ : Finset Plane)
  have hpar : {ivQ C r m, ivQ C r (m + 1)} ⊆ unitNbs M.X (mergedApex C r m) ∩ supp := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
        ⟨ivQ_mem_X C r (ctx.htri i.val i.isLt), by rw [dist_comm]; exact mergedApex_dist_left C r m⟩,
        by simp [supp]⟩
    · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
        ⟨ivQ_mem_X C r (by simpa only [m, Nat.add_assoc] using ctx.htri (i.val + 1) hi),
          by rw [dist_comm]; exact mergedApex_dist_right C r m⟩,
        by simp [supp]⟩
  have hqq := (ivQ_succ_dist_ge_one C r ctx.hT (j := m) (by have := ctx.hM; omega)).2
  have hsum := Finset.card_sdiff_add_card_inter (unitNbs M.X (mergedApex C r m)) supp
  have hdeg6_le : (unitNbs M.X (mergedApex C r m)).card = 6 →
      (ctx.subMergedExternal i hi).card ≤ 2 := by
    intro h6
    obtain ⟨u, hu, hut, hune⟩ := ctx.hdeg6_L i hi ht h6
    obtain ⟨v, hv, hvt, _⟩ := ctx.hdeg6_R i hi ht h6
    have huv : u ≠ v := fun he => hune (ctx.sub_upper_shared_eq hi hu (he ▸ hv)).1
    have hu0 : u ≠ ivQ C r m := (upper_ne_parents (by omega) (ctx.hU_sub i hu)).1
    have hu1 : u ≠ ivQ C r (m + 1) := (upper_ne_parents (by omega) (ctx.hU_sub i hu)).2
    have hv1 : v ≠ ivQ C r (m + 1) := by
      simpa only [m, Nat.add_assoc] using (upper_ne_parents (by omega) (ctx.hU_sub ⟨i.val + 1, hi⟩ hv)).1
    have hv0 : v ≠ ivQ C r m := by
      have hv' := ctx.hU_sub ⟨i.val + 1, hi⟩ hv
      rw [v10Upper_eq (by omega)] at hv'
      intro he; exact (Finset.mem_sdiff.mp hv').2 (by simp [he, show off + (i.val + 1) + 1 - 1 = m by omega])
    have hsub : {u, v, ivQ C r m, ivQ C r (m + 1)} ⊆ unitNbs M.X (mergedApex C r m) ∩ supp := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | h | h
      · exact Finset.mem_inter.mpr ⟨hut, by simp [supp, hu]⟩
      · exact Finset.mem_inter.mpr ⟨hvt, by simp [supp, hv]⟩
      · exact hpar (by simp [h])
      · exact hpar (by simp [h])
    have hc4 : ({u, v, ivQ C r m, ivQ C r (m + 1)} : Finset Plane).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, hu0, hu1]),
          Finset.card_insert_of_notMem (by simp [hv0, hv1]),
          Finset.card_pair hqq]
    have hcard := Finset.card_le_card hsub
    rw [hc4] at hcard
    change (unitNbs M.X (mergedApex C r m) \ supp).card ≤ 2
    omega
  refine ⟨?_, hdeg6_le⟩
  have hle6 := M.deg_le_six ht.1
  by_cases h6 : (unitNbs M.X (mergedApex C r m)).card = 6
  · exact le_trans (hdeg6_le h6) (by omega)
  · have hc2 := Finset.card_le_card hpar
    rw [Finset.card_pair hqq] at hc2
    change (unitNbs M.X (mergedApex C r m) \ supp).card ≤ 3
    omega

/-- Ordered external extremes for a 3-external interior merge in a sub-strip. -/
theorem sub_mergedExternal_extremes {i : Fin sz} (hi : i.val + 1 < sz)
    (ht : MergedAt C r (off + i.val + 1)) (he : (ctx.subMergedExternal i hi).card = 3) :
    let m := off + i.val + 1
    ∃ x z : ℝ, 0 ≤ x ∧ x + 2 * Real.pi / 3 ≤ z ∧ z ≤ Real.pi - intConc C r m ∧
      mergedApex C r m + uVec (walkAngle C (deg3Idx C r) m + x) ∈ ctx.subMergedExternal i hi ∧
      mergedApex C r m + uVec (walkAngle C (deg3Idx C r) m + z) ∈ ctx.subMergedExternal i hi := by
  classical
  dsimp only
  set m := off + i.val + 1
  have hsec : ∀ u ∈ ctx.subMergedExternal i hi,
      ∃ a : ℝ, 0 ≤ a ∧ a ≤ Real.pi - intConc C r m ∧
        u = mergedApex C r m + uVec (walkAngle C (deg3Idx C r) m + a) := by
    intro u hu
    have hn := (Finset.mem_sdiff.mp hu).1
    have hs := (Finset.mem_sdiff.mp hu).2
    have huX := (Finset.mem_filter.mp hn).1
    have huL : u ≠ ivQ C r m := fun h => hs (by simp [m, h])
    have huR : u ≠ ivQ C r (m + 1) := fun h => hs (by simp [m, h])
    obtain ⟨hL, hR, htcoord⟩ := merged_coordinates (C := C) (r := r) m
    have hadd_pi : ∀ a : ℝ, uVec (a + Real.pi) = -uVec a := fun a => by
      ext c; fin_cases c <;> simp [uVec, Real.cos_add_pi, Real.sin_add_pi]
    have hpL : ivQ C r m = mergedApex C r m +
        uVec (walkAngle C (deg3Idx C r) m + (4 * Real.pi / 3 - intConc C r m)) := by
      rw [htcoord, show walkAngle C (deg3Idx C r) m + (4 * Real.pi / 3 - intConc C r m) =
        (walkAngle C (deg3Idx C r) m + Real.pi / 3 - intConc C r m) + Real.pi by ring,
        hadd_pi, hL]; abel
    have hpR : ivQ C r (m + 1) = mergedApex C r m +
        uVec (walkAngle C (deg3Idx C r) m + (-Real.pi / 3)) := by
      have hv := hadd_pi (walkAngle C (deg3Idx C r) m - Real.pi / 3)
      rw [show walkAngle C (deg3Idx C r) m - Real.pi / 3 + Real.pi =
        walkAngle C (deg3Idx C r) m + 2 * Real.pi / 3 by ring] at hv
      rw [htcoord, hv, hR, show walkAngle C (deg3Idx C r) m + (-Real.pi / 3) =
        walkAngle C (deg3Idx C r) m - Real.pi / 3 by ring]; abel
    have hτnn := cleanAt_conc_nonneg (ctx.hclean (i.val + 1) (by omega) hi)
    have hτlt := ctx.sub_merged_conc_lt hi ht
    apply merged_unit_sector (by simpa only [m, Nat.add_assoc] using hτnn) hτlt (Finset.mem_filter.mp hn).2
    · rw [← hpL]; exact M.hX huX (ivQ_mem_X C r (ctx.htri i.val i.isLt)) huL
    · rw [← hpR]
      exact M.hX huX (ivQ_mem_X C r (by simpa only [m, Nat.add_assoc] using ctx.htri (i.val + 1) hi)) huR
  obtain ⟨u, v, w, huv, huw, hvw, hset⟩ := Finset.card_eq_three.mp he
  obtain ⟨a, ha0, ha1, hua⟩ := hsec u (by simp [hset])
  obtain ⟨b, hb0, hb1, hvb⟩ := hsec v (by simp [hset])
  obtain ⟨c, hc0, hc1, hwc⟩ := hsec w (by simp [hset])
  let P : ℝ → Prop := fun t => 0 ≤ t ∧ t ≤ Real.pi - intConc C r m ∧
    mergedApex C r m + uVec (walkAngle C (deg3Idx C r) m + t) ∈ ctx.subMergedExternal i hi
  have hab : a ≠ b := fun h => huv (by rw [hua, hvb, h])
  have hac : a ≠ c := fun h => huw (by rw [hua, hwc, h])
  have hbc : b ≠ c := fun h => hvw (by rw [hvb, hwc, h])
  have hord : ∃ x y z, P x ∧ P y ∧ P z ∧ x < y ∧ y < z := by
    have hPa : P a := ⟨ha0, ha1, hua ▸ (by simp [hset])⟩
    have hPb : P b := ⟨hb0, hb1, hvb ▸ (by simp [hset])⟩
    have hPc : P c := ⟨hc0, hc1, hwc ▸ (by simp [hset])⟩
    rcases lt_or_gt_of_ne hab with h1 | h1
    · rcases lt_or_gt_of_ne hbc with h2 | h2
      · exact ⟨a, b, c, hPa, hPb, hPc, h1, h2⟩
      · rcases lt_or_gt_of_ne hac with h3 | h3
        · exact ⟨a, c, b, hPa, hPc, hPb, h3, h2⟩
        · exact ⟨c, a, b, hPc, hPa, hPb, h3, h1⟩
    · rcases lt_or_gt_of_ne hac with h2 | h2
      · exact ⟨b, a, c, hPb, hPa, hPc, h1, h2⟩
      · rcases lt_or_gt_of_ne hbc with h3 | h3
        · exact ⟨b, c, a, hPb, hPc, hPa, h3, h2⟩
        · exact ⟨c, b, a, hPc, hPb, hPa, h3, h1⟩
  obtain ⟨x, y, z, hx, hy, hz, hxy, hyz⟩ := hord
  have hτnn : 0 ≤ intConc C r m := by
    simpa only [m, Nat.add_assoc] using cleanAt_conc_nonneg (ctx.hclean (i.val + 1) (by omega) hi)
  have hne : ∀ {p q : ℝ}, 0 ≤ p → q ≤ Real.pi - intConc C r m → p < q →
      mergedApex C r m + uVec (walkAngle C (deg3Idx C r) m + p) ≠
        mergedApex C r m + uVec (walkAngle C (deg3Idx C r) m + q) := by
    intro p q hp hq hpq heq
    have hu := add_left_cancel heq
    have hd : dist (uVec (walkAngle C (deg3Idx C r) m + p))
        (uVec (walkAngle C (deg3Idx C r) m + q)) ^ 2 = 0 := by rw [hu, dist_self]; norm_num
    rw [uVec_dist_sq, show walkAngle C (deg3Idx C r) m + p - (walkAngle C (deg3Idx C r) m + q) =
      -(q - p) by ring, Real.cos_neg] at hd
    have hcos := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith, by linarith⟩ (by linarith : 0 < q - p)
    rw [Real.cos_zero] at hcos; linarith
  have hX : ∀ {t : ℝ}, mergedApex C r m + uVec (walkAngle C (deg3Idx C r) m + t) ∈ ctx.subMergedExternal i hi →
      mergedApex C r m + uVec (walkAngle C (deg3Idx C r) m + t) ∈ M.X :=
    fun h => (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
  have hgap1 := unit_angle_gap (M.hX (hX hx.2.2) (hX hy.2.2) (hne hx.1 (by linarith [hz.2.1]) hxy))
  have hgap2 := unit_angle_gap (M.hX (hX hy.2.2) (hX hz.2.2) (hne (by linarith [hx.1]) hz.2.1 hyz))
  rw [abs_of_nonpos (by linarith)] at hgap1 hgap2
  exact ⟨x, z, hx.1, by linarith, hz.2.1, hx.2.2, hz.2.2⟩

/-- `2!!` in a sub-strip forces `600 * ddeg ≤ τ_i + τ_{i+1} + τ_{i+2}`. -/
theorem sub_two_bang_conc {i : Fin sz} (hi : i.val + 1 < sz)
    (h2L : (ctx.U i).card = 2) (h2R : (ctx.U ⟨i.val + 1, hi⟩).card = 2)
    (ht : MergedAt C r (off + i.val + 1)) (he : (ctx.subMergedExternal i hi).card = 3) :
    (600 : ℝ) * ddeg ≤
      ctx.τ ⟨i.val, by omega⟩ + ctx.τ ⟨i.val + 1, by omega⟩ + ctx.τ ⟨i.val + 2, by omega⟩ := by
  set m := off + i.val + 1
  obtain ⟨x, z, hx, hxz, hz, hxe, hze⟩ := ctx.sub_mergedExternal_extremes hi ht he
  have hτ_eq : ctx.τ ⟨i.val + 1, by omega⟩ = intConc C r m := by
    simpa only [m, Nat.add_assoc] using ctx.hτ_eq ⟨i.val + 1, by omega⟩ (show 1 ≤ i.val + 1 by omega) hi
  have hτnn : 0 ≤ intConc C r m := hτ_eq ▸ ctx.hτ_nn ⟨i.val + 1, by omega⟩
  -- Left other upper neighbor `uL ≠ mergedApex`
  obtain ⟨uL, huL, huLne⟩ := Finset.exists_mem_ne (by omega : 1 < (ctx.U i).card) (mergedApex C r m)
  obtain ⟨aL, haLrep, _, haLpi, _, haLhi⟩ := ctx.hU_sector i uL huL
  obtain ⟨hLcoord, hRcoord, htcoord⟩ := merged_coordinates (C := C) (r := r) m
  have htqL : mergedApex C r m = ivQ C r m + uVec (walkAngle C (deg3Idx C r) m + (Real.pi / 3 - intConc C r m)) := by
    rw [htcoord, hLcoord]; congr 2; ring
  have haLlo : 2 * Real.pi / 3 - intConc C r m ≤ aL := by
    have hd := M.hX (apexUpper_mem_X (ctx.hU_sub i huL)) ht.1 huLne
    rw [haLrep, htqL] at hd
    have hg := unit_angle_gap hd
    rcases le_abs.mp hg with h | h <;> linarith
  -- Right other upper neighbor `uR ≠ mergedApex`
  obtain ⟨uR, huR, huRne⟩ := Finset.exists_mem_ne (by omega : 1 < (ctx.U ⟨i.val + 1, hi⟩).card) (mergedApex C r m)
  obtain ⟨aR, haRrep, haR0, _, haRlo, _⟩ := ctx.hU_sector ⟨i.val + 1, hi⟩ uR huR
  have hθ : walkAngle C (deg3Idx C r) (m + 1) = walkAngle C (deg3Idx C r) m - intConc C r m := by
    rw [intConc_eq_walkAngle_sub]; ring
  have htqR : mergedApex C r m = ivQ C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + (2 * Real.pi / 3 + intConc C r m)) := by
    rw [htcoord, hRcoord, hθ, show walkAngle C (deg3Idx C r) m - intConc C r m + (2 * Real.pi / 3 + intConc C r m) =
      walkAngle C (deg3Idx C r) m + 2 * Real.pi / 3 by ring]; abel
  have haRhi : aR ≤ Real.pi / 3 + intConc C r m := by
    have hd := M.hX (apexUpper_mem_X (ctx.hU_sub ⟨i.val + 1, hi⟩ huR)) ht.1 huRne
    rw [show off + (i.val + 1) + 1 = m + 1 by omega] at haRrep
    rw [haRrep, htqR] at hd
    have hg := unit_angle_gap hd
    rcases le_abs.mp hg with h | h <;> linarith
  -- Separation between `z`-external and `uL`, and between `x`-external and `uR`!
  have hneL : mergedApex C r m + uVec (walkAngle C (deg3Idx C r) m + z) ≠ uL := by
    intro h; exact (Finset.mem_sdiff.mp hze).2 (by rw [h]; simp [huL])
  have hneR : mergedApex C r m + uVec (walkAngle C (deg3Idx C r) m + x) ≠ uR := by
    intro h; exact (Finset.mem_sdiff.mp hxe).2 (by rw [h]; simp [huR])
  have hdL := M.hX (Finset.mem_filter.mp (Finset.mem_sdiff.mp hze).1).1 (apexUpper_mem_X (ctx.hU_sub i huL)) hneL
  have hdR := M.hX (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxe).1).1 (apexUpper_mem_X (ctx.hU_sub ⟨i.val + 1, hi⟩ huR)) hneR
  rw [htqL, haLrep, add_assoc, ← rotVec_uVec, ← rotVec_uVec, ← rotVec_uVec, ← rotVec_add, dist_translate_rotVec] at hdL
  have hLbound : z ≤ aL := by
    by_contra h
    have hlt := three_unit_arc_lt (show Real.pi / 3 - intConc C r m < aL by linarith [Real.pi_pos])
      (show aL < z by linarith) (show z - (Real.pi / 3 - intConc C r m) < Real.pi by linarith [Real.pi_pos])
    rw [add_comm (uVec z)] at hlt; linarith
  have htqR' : mergedApex C r m = ivQ C r (m + 1) + uVec (walkAngle C (deg3Idx C r) m + 2 * Real.pi / 3) := by
    rw [htcoord, hRcoord]; abel
  have huR' : uR = ivQ C r (m + 1) + uVec (walkAngle C (deg3Idx C r) m + (aR - intConc C r m)) := by
    rw [show off + (i.val + 1) + 1 = m + 1 by omega, hθ] at haRrep
    convert haRrep using 1; congr 2; ring
  rw [htqR', huR', add_assoc, ← rotVec_uVec, ← rotVec_uVec, ← rotVec_uVec, ← rotVec_add, dist_translate_rotVec] at hdR
  have hRbound : aR - intConc C r m ≤ x := by
    by_contra h
    have hlt := three_unit_arc_lt (show x < aR - intConc C r m by linarith)
      (show aR - intConc C r m < 2 * Real.pi / 3 by linarith [Real.pi_pos])
      (show 2 * Real.pi / 3 - x < Real.pi by linarith [Real.pi_pos])
    linarith
  have hpi := pi_div_three_eq_ddeg
  linarith [haLhi, haRlo, hxz, hLbound, hRbound]

/-- Local right-escape (`2!`) angular drop on three consecutive sub-strip columns `i, i+1, i+2`. -/
theorem sub_right_escape_angle {i : Fin sz} (hi2 : i.val + 2 < sz)
    (A : ctx.SubSpanAngles i) (B : ctx.SubSpanAngles ⟨i.val + 2, hi2⟩)
    (hB2 : (ctx.U ⟨i.val + 2, hi2⟩).card = 2)
    (ht : MergedAt C r (off + i.val + 2))
    (he : (ctx.subMergedExternal ⟨i.val + 1, by omega⟩ hi2).card = 3)
    (hn : dist (mergedApex C r (off + i.val + 2)) A.s ≠ 1) :
    B.aR - A.aR ≤ -Real.pi / 3 +
      2 * (ctx.τ ⟨i.val + 1, by omega⟩ + ctx.τ ⟨i.val + 2, by omega⟩) := by
  set j := off + i.val + 1
  have hτ1 : ctx.τ ⟨i.val + 1, by omega⟩ = intConc C r j := by
    simpa only [j, Nat.add_assoc] using ctx.hτ_eq ⟨i.val + 1, by omega⟩ (show 1 ≤ i.val + 1 by omega) (show i.val + 1 < sz by omega)
  have hτ2 : ctx.τ ⟨i.val + 2, by omega⟩ = intConc C r (j + 1) := by
    simpa only [j, Nat.add_assoc] using ctx.hτ_eq ⟨i.val + 2, by omega⟩ (show 1 ≤ i.val + 2 by omega) hi2
  obtain ⟨x, z, hx, hxz, hz, hxe, hze⟩ :=
    ctx.sub_mergedExternal_extremes (i := ⟨i.val + 1, by omega⟩) hi2
      (by simpa only [Nat.add_assoc] using ht) he
  have hτ1nn : 0 ≤ intConc C r j := hτ1 ▸ ctx.hτ_nn ⟨i.val + 1, by omega⟩
  have hτ2nn : 0 ≤ intConc C r (j + 1) := hτ2 ▸ ctx.hτ_nn ⟨i.val + 2, by omega⟩
  have hgap := B.gap; rw [hB2] at hgap; norm_num at hgap
  have hBhi := B.hL_hi
  rw [hτ2] at hBhi
  have hbhi : B.aR - intConc C r (j + 1) < 2 * Real.pi / 3 := by linarith [Real.pi_pos]
  have hneB : mergedApex C r (j + 1) + uVec (walkAngle C (deg3Idx C r) (j + 1) + x) ≠ B.s := by
    intro h
    have hxe' : mergedApex C r (j + 1) + uVec (walkAngle C (deg3Idx C r) (j + 1) + x) ∈
        ctx.subMergedExternal ⟨i.val + 1, by omega⟩ hi2 := by simpa only [j, Nat.add_assoc] using hxe
    exact (Finset.mem_sdiff.mp hxe').2 (by rw [h]; simp [B.hs])
  have hxX : mergedApex C r (j + 1) + uVec (walkAngle C (deg3Idx C r) (j + 1) + x) ∈ M.X := by
    have hxe' : mergedApex C r (j + 1) + uVec (walkAngle C (deg3Idx C r) (j + 1) + x) ∈
        ctx.subMergedExternal ⟨i.val + 1, by omega⟩ hi2 := by simpa only [j, Nat.add_assoc] using hxe
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxe').1).1
  have hdB := M.hX hxX (apexUpper_mem_X (ctx.hU_sub ⟨i.val + 2, hi2⟩ B.hs)) hneB
  have hθ : walkAngle C (deg3Idx C r) (j + 2) =
      walkAngle C (deg3Idx C r) (j + 1) - intConc C r (j + 1) := by
    rw [intConc_eq_walkAngle_sub]; ring
  obtain ⟨_, hqr, htc⟩ := merged_coordinates (C := C) (r := r) (j + 1)
  have htq : mergedApex C r (j + 1) = ivQ C r (j + 2) +
      uVec (walkAngle C (deg3Idx C r) (j + 1) + 2 * Real.pi / 3) := by rw [hqr, htc]; abel
  have hBr : B.s = ivQ C r (j + 2) +
      uVec (walkAngle C (deg3Idx C r) (j + 1) + (B.aR - intConc C r (j + 1))) := by
    have h := B.hs_rep
    rw [show off + (i.val + 2) + 1 = j + 2 by omega, hθ] at h
    convert h using 1; congr 2; ring
  rw [htq, hBr, add_assoc, ← rotVec_uVec, ← rotVec_uVec, ← rotVec_uVec,
    ← rotVec_add, dist_translate_rotVec] at hdB
  have hright : B.aR - intConc C r (j + 1) ≤ x := by
    by_contra h
    have hd := three_unit_arc_lt (show x < B.aR - intConc C r (j + 1) by linarith)
      hbhi (show 2 * Real.pi / 3 - x < Real.pi by linarith [Real.pi_pos])
    linarith
  have hze' : mergedApex C r (j + 1) + uVec (walkAngle C (deg3Idx C r) (j + 1) + z) ∈
      ctx.subMergedExternal ⟨i.val + 1, by omega⟩ hi2 := by simpa only [j, Nat.add_assoc] using hze
  have hzX := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hze').1).1
  have hneA : mergedApex C r (j + 1) + uVec (walkAngle C (deg3Idx C r) (j + 1) + z) ≠ A.s := by
    intro h
    have hd := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hze').1).2
    exact hn (h ▸ hd)
  have hdA := M.hX hzX (apexUpper_mem_X (ctx.hU_sub i A.hs)) hneA
  have hθj : walkAngle C (deg3Idx C r) (j + 1) =
      walkAngle C (deg3Idx C r) j - intConc C r j := by rw [intConc_eq_walkAngle_sub]; ring
  rw [merged_next_displacement j, A.hs_rep, hθj,
    show walkAngle C (deg3Idx C r) j - intConc C r j + z =
      walkAngle C (deg3Idx C r) j + (z - intConc C r j) by ring,
    ← rotVec_uVec, ← rotVec_uVec, add_assoc, ← rotVec_add, dist_translate_rotVec] at hdA
  have hRlo : Real.pi / 3 - intConc C r j ≤ A.aR := hτ1 ▸ A.hR_lo
  have hbound := escape_angle_bound hτ1nn hτ2nn hRlo
    (show z - intConc C r j ≤ Real.pi - intConc C r j - intConc C r (j + 1) by
      simp only [j, Nat.add_assoc] at hz ⊢; linarith)
    (show 1 ≤ escapeSq (intConc C r j) (intConc C r (j + 1)) A.aR (z - intConc C r j) by
      unfold escapeSq; nlinarith)
  rw [hτ1, hτ2]; linarith

/-- Local left-escape (non-star `1L`) angular drop on three consecutive sub-strip columns `i, i+1, i+2`. -/
theorem sub_left_escape_angle {i : Fin sz} (hi2 : i.val + 2 < sz)
    (A : ctx.SubSpanAngles i) (B : ctx.SubSpanAngles ⟨i.val + 2, hi2⟩)
    (hA2 : (ctx.U i).card = 2)
    (ht : MergedAt C r (off + i.val + 1))
    (he : (ctx.subMergedExternal i (by omega)).card = 3)
    (hn : dist (mergedApex C r (off + i.val + 1)) B.l ≠ 1) :
    B.aL - A.aL ≤ -Real.pi / 3 +
      2 * (ctx.τ ⟨i.val + 1, by omega⟩ + ctx.τ ⟨i.val + 2, by omega⟩) := by
  set j := off + i.val + 1
  have hτ1 : ctx.τ ⟨i.val + 1, by omega⟩ = intConc C r j := by
    simpa only [j, Nat.add_assoc] using ctx.hτ_eq ⟨i.val + 1, by omega⟩ (show 1 ≤ i.val + 1 by omega) (show i.val + 1 < sz by omega)
  have hτ2 : ctx.τ ⟨i.val + 2, by omega⟩ = intConc C r (j + 1) := by
    simpa only [j, Nat.add_assoc] using ctx.hτ_eq ⟨i.val + 2, by omega⟩ (show 1 ≤ i.val + 2 by omega) hi2
  obtain ⟨x, z, hx, hxz, hz, hxe, hze⟩ := ctx.sub_mergedExternal_extremes (i := i) (by omega) ht he
  have hτ1nn : 0 ≤ intConc C r j := hτ1 ▸ ctx.hτ_nn ⟨i.val + 1, by omega⟩
  have hτ2nn : 0 ≤ intConc C r (j + 1) := hτ2 ▸ ctx.hτ_nn ⟨i.val + 2, by omega⟩
  have hgap := A.gap; rw [hA2] at hgap; norm_num at hgap
  have hAlo : Real.pi / 3 - intConc C r j ≤ A.aR := hτ1 ▸ A.hR_lo
  have halo : Real.pi / 3 - intConc C r j < A.aL := by linarith [Real.pi_pos]
  have hneA : mergedApex C r j + uVec (walkAngle C (deg3Idx C r) j + z) ≠ A.l := by
    intro h; exact (Finset.mem_sdiff.mp hze).2 (by rw [h]; simp [A.hl])
  have hzX := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hze).1).1
  have hdA := M.hX hzX (apexUpper_mem_X (ctx.hU_sub i A.hl)) hneA
  obtain ⟨hql, _, htc⟩ := merged_coordinates (C := C) (r := r) j
  have htq : mergedApex C r j = ivQ C r j +
      uVec (walkAngle C (deg3Idx C r) j + (Real.pi / 3 - intConc C r j)) := by
    rw [hql, htc]; congr 2; ring
  rw [htq, A.hl_rep, add_assoc, ← rotVec_uVec, ← rotVec_uVec, ← rotVec_uVec,
    ← rotVec_add, dist_translate_rotVec] at hdA
  have hleft : z ≤ A.aL := by
    by_contra h
    have hd := three_unit_arc_lt halo (show A.aL < z by linarith)
      (show z - (Real.pi / 3 - intConc C r j) < Real.pi by linarith [Real.pi_pos])
    rw [add_comm (uVec z)] at hd; linarith
  have hxX := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxe).1).1
  have hneB : mergedApex C r j + uVec (walkAngle C (deg3Idx C r) j + x) ≠ B.l := by
    intro h
    have hd := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxe).1).2
    exact hn (h ▸ hd)
  have hdB := M.hX hxX (apexUpper_mem_X (ctx.hU_sub ⟨i.val + 2, hi2⟩ B.hl)) hneB
  have hθ : walkAngle C (deg3Idx C r) j = walkAngle C (deg3Idx C r) (j + 2) +
      intConc C r j + intConc C r (j + 1) := by
    rw [intConc_eq_walkAngle_sub, intConc_eq_walkAngle_sub]; ring
  have hBr : B.l = ivQ C r (j + 2) + uVec (walkAngle C (deg3Idx C r) (j + 2) + B.aL) := by
    simpa only [show off + (i.val + 2) + 1 = j + 2 by omega] using B.hl_rep
  -- Local reflection `flip` without private upstream helper:
  let flip : Plane → Plane := fun v => !₂[-v 0, v 1]
  have hflip_uVec : ∀ a : ℝ, flip (uVec a) = uVec (Real.pi - a) := fun a => by
    ext c; fin_cases c <;> simp [flip, uVec, Real.cos_pi_sub, Real.sin_pi_sub]
  have hflip_dist : ∀ u v : Plane, dist (flip u) (flip v) = dist u v := fun u v => by
    have he2 : dist (flip u) (flip v) ^ 2 = dist u v ^ 2 := by
      rw [plane_dist_sq, plane_dist_sq]; simp [flip]; ring
    nlinarith [dist_nonneg (x := u) (y := v), dist_nonneg (x := flip u) (y := flip v)]
  have hprev : mergedApex C r j = ivQ C r (j + 2) + rotVec (walkAngle C (deg3Idx C r) (j + 2))
      (flip (escapeVec (intConc C r (j + 1)) (intConc C r j))) := by
    obtain ⟨_, hr, ht'⟩ := merged_coordinates (C := C) (r := r) j
    obtain ⟨hl', hr', _⟩ := merged_coordinates (C := C) (r := r) (j + 1)
    have hq : mergedApex C r j = ivQ C r (j + 1) +
        uVec (walkAngle C (deg3Idx C r) j + 2 * Real.pi / 3) := by rw [hr, ht']; abel
    have hθ1 : walkAngle C (deg3Idx C r) j =
        walkAngle C (deg3Idx C r) (j + 1) + intConc C r j := by rw [intConc_eq_walkAngle_sub]; ring
    have hθ2 : walkAngle C (deg3Idx C r) (j + 2) =
        walkAngle C (deg3Idx C r) (j + 1) - intConc C r (j + 1) := by
      rw [intConc_eq_walkAngle_sub C r (j + 1)]; ring
    have hfa : ∀ u v : Plane, flip (u + v) = flip u + flip v := fun u v => by
      ext c; fin_cases c <;> simp [flip]; ring
    rw [hq, hl', hr']; simp only [escapeVec, hfa, hflip_uVec, rotVec_add, rotVec_uVec]
    rw [show walkAngle C (deg3Idx C r) (j + 2) + (Real.pi - -Real.pi / 3) =
        (walkAngle C (deg3Idx C r) (j + 1) + Real.pi / 3 - intConc C r (j + 1)) + Real.pi by rw [hθ2]; ring,
      Erdos1066.Lower19_72.OuterM1Credits.uVec_shift_pi,
      show walkAngle C (deg3Idx C r) (j + 2) + (Real.pi - (Real.pi / 3 - intConc C r (j + 1))) =
        walkAngle C (deg3Idx C r) (j + 1) + 2 * Real.pi / 3 by rw [hθ2]; ring,
      show walkAngle C (deg3Idx C r) (j + 2) +
        (Real.pi - (Real.pi / 3 - intConc C r (j + 1) - intConc C r j)) =
        walkAngle C (deg3Idx C r) j + 2 * Real.pi / 3 by rw [hθ2, hθ1]; ring]
    abel
  have hfa : ∀ u v : Plane, flip (u + v) = flip u + flip v := fun u v => by
    ext c; fin_cases c <;> simp [flip]; ring
  have hff : ∀ v : Plane, flip (flip v) = v := fun v => by ext c; fin_cases c <;> simp [flip]
  rw [hprev, hBr, hθ,
    show walkAngle C (deg3Idx C r) (j + 2) + intConc C r j + intConc C r (j + 1) + x =
      walkAngle C (deg3Idx C r) (j + 2) + (x + intConc C r j + intConc C r (j + 1)) by ring,
    ← rotVec_uVec (walkAngle C (deg3Idx C r) (j + 2)) (x + intConc C r j + intConc C r (j + 1)),
    ← rotVec_uVec (walkAngle C (deg3Idx C r) (j + 2)) B.aL,
    add_assoc, ← rotVec_add, dist_translate_rotVec,
    ← hflip_dist, hfa, hff, hflip_uVec, hflip_uVec] at hdB
  have hBhi : B.aL ≤ 2 * Real.pi / 3 + intConc C r (j + 1) := hτ2 ▸ B.hL_hi
  have hbound := escape_angle_bound hτ2nn hτ1nn
    (show Real.pi / 3 - intConc C r (j + 1) ≤ Real.pi - B.aL by linarith)
    (show Real.pi - (x + intConc C r j + intConc C r (j + 1)) ≤
      Real.pi - intConc C r (j + 1) - intConc C r j by linarith)
    (show 1 ≤ escapeSq (intConc C r (j + 1)) (intConc C r j)
      (Real.pi - B.aL) (Real.pi - (x + intConc C r j + intConc C r (j + 1))) by
      unfold escapeSq; nlinarith)
  rw [hτ1, hτ2]; linarith

/-- Local geometric route for step `n` (`col n → col (n+1)`) inside `SubStripCtx`. -/
noncomputable def subRouteAt (n : ℕ) : V10Route := by
  classical
  exact
    if h : n + 1 < sz then
      if MergedAt C r (off + n + 1) then
        if ctx.subColState n = .st2 ∧ ctx.subColState (n + 1) = .st2 then
          ⟨if (ctx.subMergedExternal ⟨n, by omega⟩ h).card ≤ 2 then .two else .three,
            false, false, false⟩
        else if ctx.subColState n = .st1R ∧ ctx.subColState (n + 1) = .st2 ∧
            1 ≤ n ∧ ctx.subColState (n - 1) = .st2 then
          let star := decide ((ctx.subMergedExternal ⟨n, by omega⟩ h).card ≤ 2 ∨
            dist (mergedApex C r (off + n + 1)) (ctx.subRightPoint (n - 1)) = 1)
          ⟨if star then .two else .three, star, false, false⟩
        else if ctx.subColState n = .st2 ∧ ctx.subColState (n + 1) = .st1L ∧
            n + 2 < sz ∧ frozenMulti (ctx.subColState (n + 2)) = true then
          let star := decide ((ctx.subMergedExternal ⟨n, by omega⟩ h).card ≤ 2 ∨
            dist (mergedApex C r (off + n + 1)) (ctx.subLeftPoint (n + 2)) = 1)
          ⟨if star then .two else .three, false, star, false⟩
        else ⟨.three, false, false, (ctx.subColState (n + 1)).is3⟩
      else ⟨.absent, false, false, false⟩
    else ⟨.absent, false, false, false⟩

/-- Local raw branch choice matching `subRouteAt`. -/
noncomputable def subBranchAt (n : ℕ) (s : FrozenState) : FrozenBranch := by
  classical
  let bs := frozenBranches s (n + 2) (ctx.subColState (n + 1))
  exact if h : ∃ b ∈ bs, b.route = ctx.subRouteAt n then Classical.choose h
    else { budget := .absent, addTele := 0, age := 0, busy := true }

/-- Local raw frozen-state trace on `SubStripCtx` (`n = 0 .. sz - 1`). -/
noncomputable def subRawState : ℕ → FrozenState
  | 0 => frozenInit (ctx.subColState 0)
  | n + 1 =>
    let s := subRawState n
    frozenAdvance s (n + 2) (ctx.subColState (n + 1)) (ctx.subBranchAt n s)

noncomputable def subRawBranch (n : ℕ) : FrozenBranch :=
  ctx.subBranchAt n (ctx.subRawState n)

theorem subRawState_prev (n : ℕ) : (ctx.subRawState n).prev = ctx.subColState n := by
  cases n with
  | zero => rfl
  | succ k => simp [subRawState, frozenAdvance]

theorem subRawState_prevPrev (n : ℕ) :
    (ctx.subRawState (n + 1)).prevPrev = ctx.subColState n := by
  simp [subRawState, frozenAdvance, ctx.subRawState_prev]

theorem subRawState_oneXValid (n : ℕ) : (ctx.subRawState n).OneXValid := by
  induction n with
  | zero => simp [subRawState, frozenInit, FrozenState.OneXValid]
  | succ n ih => exact frozenAdvance_oneXValid _ _ _ _

open scoped Classical in
/-- Composable spine arcs on `SubStripCtx` (in the `< 600 * ddeg` regime: no `.st3`, no `2!!`). -/
inductive SubSpineArc (lo n : ℕ) : (ℕ × Bool) → (ℕ × Bool) → ℤ → Prop where
  | inside (j : ℕ) (hj : j ≤ n) (hM : lo + j < sz) :
      SubSpineArc lo n (j, false) (j, true) (((ctx.U ⟨lo + j, hM⟩).card - 1 : ℕ) : ℤ)
  | link (j : ℕ) (hj : j + 1 ≤ n) :
      SubSpineArc lo n (j, true) (j + 1, false)
        (if MergedAt C r (off + lo + j + 1) then -1 else 0)
  | rightEscape (j : ℕ) (hj : j + 2 ≤ n) (hM : lo + j + 2 < sz)
      (h2 : (ctx.U ⟨lo + j + 2, hM⟩).card = 2)
      (ht : MergedAt C r (off + lo + j + 2))
      (he : (ctx.subMergedExternal ⟨lo + j + 1, by omega⟩ hM).card = 3)
      (hn : dist (mergedApex C r (off + lo + j + 2)) (ctx.subRightPoint (lo + j)) ≠ 1) :
      SubSpineArc lo n (j, true) (j + 2, true) 1
  | leftEscape (j : ℕ) (hj : j + 2 ≤ n) (hM : lo + j + 2 < sz)
      (h2 : (ctx.U ⟨lo + j, by omega⟩).card = 2)
      (ht : MergedAt C r (off + lo + j + 1))
      (he : (ctx.subMergedExternal ⟨lo + j, by omega⟩ (show lo + j + 1 < sz by omega)).card = 3)
      (hn : dist (mergedApex C r (off + lo + j + 1)) (ctx.subLeftPoint (lo + j + 2)) ≠ 1) :
      SubSpineArc lo n (j, false) (j + 2, false) 1
  | bridge (i j : ℕ) (hij : i < j) (hj : j ≤ n) :
      SubSpineArc lo n (i, true) (j, false) (-1)

inductive SubSpinePath (lo n : ℕ) : (ℕ × Bool) → (ℕ × Bool) → ℤ → Prop where
  | nil (x : ℕ × Bool) : SubSpinePath lo n x x 0
  | cons {x y z : ℕ × Bool} {w v : ℤ}
      (he : ctx.SubSpineArc lo n x y w) (hp : SubSpinePath lo n y z v) :
      SubSpinePath lo n x z (w + v)

omit ctx in
theorem SubSpinePath.trans {ctx : SubStripCtx C r off sz} {lo n : ℕ} {x y z : ℕ × Bool} {w v : ℤ}
    (h₁ : ctx.SubSpinePath lo n x y w) (h₂ : ctx.SubSpinePath lo n y z v) :
    ctx.SubSpinePath lo n x z (w + v) := by
  induction h₁ with
  | nil _ => simpa using h₂
  | cons he _ ih => simpa only [add_assoc] using SubSpinePath.cons he (ih h₂)

omit ctx in
theorem SubSpinePath.appendArc {ctx : SubStripCtx C r off sz} {lo n : ℕ} {x y z : ℕ × Bool} {w v : ℤ}
    (h : ctx.SubSpinePath lo n x y w) (he : ctx.SubSpineArc lo n y z v) :
    ctx.SubSpinePath lo n x z (w + v) := by
  simpa only [add_zero] using h.trans (SubSpinePath.cons he (SubSpinePath.nil z))

/-- Local potential function at spine node `(j, b)` on `SubStripCtx`. -/
noncomputable def subNodeAng (lo : ℕ) (x : ℕ × Bool) : ℝ :=
  if x.2 then ctx.subAngleR (lo + x.1) else ctx.subAngleL (lo + x.1)

omit ctx in
/-- Every `SubSpineArc` satisfies the exact telescoping angular bound. -/
theorem SubSpineArc.ineq {ctx : SubStripCtx C r off sz} {lo n : ℕ} {x y : ℕ × Bool} {w : ℤ}
    (hM : lo + n < sz) (hpos : ∀ j, (hj : j ≤ n) → (ctx.U ⟨lo + j, by omega⟩).Nonempty)
    (he : ctx.SubSpineArc lo n x y w) :
    ctx.subNodeAng lo y - ctx.subNodeAng lo x ≤
      -(w : ℝ) * (Real.pi / 3) + 2 * (ctx.subConc (lo + 1) y.1 - ctx.subConc (lo + 1) x.1) := by
  have hA : ∀ k (hk1 : lo ≤ k) (hk2 : k ≤ lo + n), ∃ A : ctx.SubSpanAngles ⟨k, by omega⟩,
      ctx.subChosenSpan ⟨k, by omega⟩ = some A ∧
      ctx.subAngleL k = A.aL ∧ ctx.subAngleR k = A.aR ∧
      ctx.subLeftPoint k = A.l ∧ ctx.subRightPoint k = A.s := by
    intro k hk1 hk2
    have hpk : (ctx.U ⟨k, by omega⟩).Nonempty := by
      have heq : (⟨k, by omega⟩ : Fin sz) = ⟨lo + (k - lo), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]; exact hpos (k - lo) (by omega)
    obtain ⟨A, hA⟩ := ctx.subChosenSpan_exists ⟨k, by omega⟩ hpk
    refine ⟨A, hA, ?_, ?_, ?_, ?_⟩ <;> simp [subAngleL, subAngleR, subLeftPoint, subRightPoint,
      show k < sz by omega, hA]
  have hsub_diff : ∀ a b : ℕ, a ≤ b → b ≤ n →
      ctx.subConc (lo + 1) b - ctx.subConc (lo + 1) a =
        ∑ j : Fin (sz + 1), if lo + 1 + a ≤ j.val ∧ j.val < lo + 1 + b then ctx.τ j else 0 := by
    intro a b hab _
    unfold subConc
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> first | omega | ring
  cases he with
  | inside j hj hMj =>
    obtain ⟨A, _, hL, hR, _, _⟩ := hA (lo + j) (by omega) (by omega)
    dsimp only [subNodeAng]
    simp only [Bool.false_eq_true, ite_true, ite_false, hL, hR, sub_self, mul_zero, add_zero, Int.cast_natCast]
    linarith [A.gap]
  | link j hj =>
    obtain ⟨A, _, _, hRA, _, _⟩ := hA (lo + j) (by omega) (by omega)
    obtain ⟨B, _, hLB, _, _, _⟩ := hA (lo + j + 1) (by omega) (by omega)
    have hdiff : ctx.subConc (lo + 1) (j + 1) - ctx.subConc (lo + 1) j = ctx.τ ⟨lo + j + 1, by omega⟩ := by
      rw [hsub_diff j (j + 1) (by omega) hj]
      classical
      let j0 : Fin (sz + 1) := ⟨lo + j + 1, by omega⟩
      rw [← Finset.sum_subset (Finset.subset_univ {j0}) (fun k _ hk => by
        have hne : k.val ≠ lo + j + 1 := fun h => hk (Finset.mem_singleton.mpr (Fin.ext h))
        split_ifs with h; omega; rfl), Finset.sum_singleton]
      simp only [j0]; split_ifs <;> first | omega | rfl
    dsimp only [subNodeAng]
    rw [show lo + (j + 1) = lo + j + 1 by omega]
    simp only [Bool.false_eq_true, ite_true, ite_false, hRA, hLB, hdiff]
    by_cases hm : MergedAt C r (off + lo + j + 1)
    · rw [ite_eq_left hm]
      have h1 := A.hR_lo; have h2 := B.hL_hi
      push_cast; linarith
    · rw [ite_eq_right hm]
      have hdisj := ctx.sub_not_merged_disjoint (i := ⟨lo + j, by omega⟩) (show lo + j + 1 < sz by omega)
        (by simpa only [Nat.add_assoc] using hm)
      have hne : A.s ≠ B.l := fun h => Finset.disjoint_left.mp hdisj A.hs (h ▸ B.hl)
      have hd := M.hX (apexUpper_mem_X (ctx.hU_sub _ A.hs)) (apexUpper_mem_X (ctx.hU_sub _ B.hl)) hne
      have hτeq : ctx.τ ⟨lo + j + 1, by omega⟩ = intConc C r (off + lo + j + 1) := by
        simpa only [Nat.add_assoc] using ctx.hτ_eq ⟨lo + j + 1, by omega⟩ (show 1 ≤ lo + j + 1 by omega) (show lo + j + 1 < sz by omega)
      have hc := ctx.hclean (lo + j + 1) (by omega) (by omega)
      have hθ : walkAngle C (deg3Idx C r) (off + lo + j + 2) =
          walkAngle C (deg3Idx C r) (off + lo + j + 1) - intConc C r (off + lo + j + 1) := by
        rw [intConc_eq_walkAngle_sub]; ring
      have heL := edge_uVec_eq C (deg3Idx C r) (off + lo + j + 1)
      have heR := edge_uVec_eq C (deg3Idx C r) (off + lo + j + 2)
      rw [A.hs_rep, B.hl_rep, show off + (lo + j + 1) + 1 = off + lo + j + 2 by omega,
        show off + (lo + j) + 1 = off + lo + j + 1 by omega, hθ] at hd
      rw [hθ] at heR
      have hRlo : Real.pi / 3 - intConc C r (off + lo + j + 1) ≤ A.aR := hτeq ▸ A.hR_lo
      have hLhi : B.aL ≤ 2 * Real.pi / 3 + intConc C r (off + lo + j + 1) := hτeq ▸ B.hL_hi
      have hph := outer_phase_shift_unmerged heL heR (by simpa only [Nat.add_assoc] using cleanAt_conc_nonneg hc)
        (intConc_le_two_pi_div_three C r (off + lo + j + 1)) hRlo hLhi hd
      rw [hτeq]; push_cast; linarith
  | rightEscape j hj hMj h2 ht he hn =>
    obtain ⟨A, _, _, hRA, _, hSA⟩ := hA (lo + j) (by omega) (by omega)
    obtain ⟨B, _, _, hRB, _, _⟩ := hA (lo + j + 2) (by omega) (by omega)
    have hdiff : ctx.subConc (lo + 1) (j + 2) - ctx.subConc (lo + 1) j =
        ctx.τ ⟨lo + j + 1, by omega⟩ + ctx.τ ⟨lo + j + 2, by omega⟩ := by
      rw [hsub_diff j (j + 2) (by omega) hj]
      classical
      let j1 : Fin (sz + 1) := ⟨lo + j + 1, by omega⟩
      let j2 : Fin (sz + 1) := ⟨lo + j + 2, by omega⟩
      rw [← Finset.sum_subset (Finset.subset_univ {j1, j2}) (fun k _ hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, j1, j2] at hk
        split_ifs with h; omega; rfl), Finset.sum_pair (by simp [Fin.ext_iff, j1, j2])]
      simp only [j1, j2]; split_ifs <;> first | omega | rfl
    dsimp only [subNodeAng]
    rw [show lo + (j + 2) = lo + j + 2 by omega]
    simp only [ite_true, hRA, hRB, hdiff]
    have hre := ctx.sub_right_escape_angle (i := ⟨lo + j, by omega⟩) (show lo + j + 2 < sz by omega) A
      B h2 (by simpa only [Nat.add_assoc] using ht) he (by rw [← hSA]; simpa only [Nat.add_assoc] using hn)
    push_cast; linarith
  | leftEscape j hj hMj h2 ht he hn =>
    obtain ⟨A, _, hLA, _, _, _⟩ := hA (lo + j) (by omega) (by omega)
    obtain ⟨B, _, hLB, _, hLBp, _⟩ := hA (lo + j + 2) (by omega) (by omega)
    have hdiff : ctx.subConc (lo + 1) (j + 2) - ctx.subConc (lo + 1) j =
        ctx.τ ⟨lo + j + 1, by omega⟩ + ctx.τ ⟨lo + j + 2, by omega⟩ := by
      rw [hsub_diff j (j + 2) (by omega) hj]
      classical
      let j1 : Fin (sz + 1) := ⟨lo + j + 1, by omega⟩
      let j2 : Fin (sz + 1) := ⟨lo + j + 2, by omega⟩
      rw [← Finset.sum_subset (Finset.subset_univ {j1, j2}) (fun k _ hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, j1, j2] at hk
        split_ifs with h; omega; rfl), Finset.sum_pair (by simp [Fin.ext_iff, j1, j2])]
      simp only [j1, j2]; split_ifs <;> first | omega | rfl
    dsimp only [subNodeAng]
    rw [show lo + (j + 2) = lo + j + 2 by omega]
    simp only [Bool.false_eq_true, ite_false, hLA, hLB, hdiff]
    have hle := ctx.sub_left_escape_angle (i := ⟨lo + j, by omega⟩) (show lo + j + 2 < sz by omega) A
      B h2 (by simpa only [Nat.add_assoc] using ht) he (by rw [← hLBp]; simpa only [Nat.add_assoc] using hn)
    push_cast; linarith
  | bridge i j hij hj =>
    obtain ⟨A, _, _, hRA, _, _⟩ := hA (lo + i) (by omega) (by omega)
    obtain ⟨B, _, hLB, _, _, _⟩ := hA (lo + j) (by omega) (by omega)
    have hdiff : ctx.τ ⟨lo + i + 1, by omega⟩ + ctx.τ ⟨lo + j, by omega⟩ ≤
        2 * (ctx.subConc (lo + 1) j - ctx.subConc (lo + 1) i) := by
      rw [hsub_diff i j (by omega) hj]
      classical
      by_cases heq : lo + i + 1 = lo + j
      · let j0 : Fin (sz + 1) := ⟨lo + i + 1, by omega⟩
        have hle : ctx.τ j0 ≤ ∑ k : Fin (sz + 1), if lo + 1 + i ≤ k.val ∧ k.val < lo + 1 + j then ctx.τ k else 0 := by
          have := Finset.single_le_sum (f := fun k : Fin (sz + 1) =>
            if lo + 1 + i ≤ k.val ∧ k.val < lo + 1 + j then ctx.τ k else 0)
            (fun k _ => by split_ifs; exact ctx.hτ_nn k; exact le_rfl) (Finset.mem_univ j0)
          simp only [j0, show lo + 1 + i ≤ lo + i + 1 ∧ lo + i + 1 < lo + 1 + j by omega, and_self, ite_true] at this
          exact this
        have hτe : ctx.τ ⟨lo + j, by omega⟩ = ctx.τ j0 := congrArg ctx.τ (Fin.ext (by dsimp [j0]; omega))
        rw [hτe]; linarith
      · let j1 : Fin (sz + 1) := ⟨lo + i + 1, by omega⟩
        let j2 : Fin (sz + 1) := ⟨lo + j, by omega⟩
        have h12 : j1 ≠ j2 := fun h => heq (congrArg Fin.val h)
        have hle : ctx.τ j1 + ctx.τ j2 ≤ ∑ k : Fin (sz + 1),
            if lo + 1 + i ≤ k.val ∧ k.val < lo + 1 + j then ctx.τ k else 0 := by
          have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : Fin (sz + 1) =>
              if lo + 1 + i ≤ k.val ∧ k.val < lo + 1 + j then ctx.τ k else 0)
            (Finset.subset_univ {j1, j2})
            (fun k _ _ => by split_ifs; exact ctx.hτ_nn k; exact le_rfl)
          rw [Finset.sum_pair h12] at hsub
          simp only [j1, j2, show lo + 1 + i ≤ lo + i + 1 ∧ lo + i + 1 < lo + 1 + j by omega,
            show lo + 1 + i ≤ lo + j ∧ lo + j < lo + 1 + j by omega, and_self, ite_true] at hsub
          exact hsub
        have hnn := add_nonneg (ctx.hτ_nn j1) (ctx.hτ_nn j2)
        linarith
    dsimp only [subNodeAng]
    simp only [Bool.false_eq_true, ite_true, ite_false, hRA, hLB]
    push_cast; linarith [A.hR_lo, B.hL_hi]

omit ctx in
/-- Telescoping bound of any `SubSpinePath`: weight `k + 1` earns `k * (300 * ddeg)` inside `[lo, lo + n + 2)`. -/
theorem SubSpinePath.conc_bound {ctx : SubStripCtx C r off sz} {lo n : ℕ} {k : ℕ}
    (hM : lo + n < sz) (hpos : ∀ j, (hj : j ≤ n) → (ctx.U ⟨lo + j, by omega⟩).Nonempty)
    (hp : ctx.SubSpinePath lo n (0, false) (n, true) ((k : ℤ) + 1)) :
    (k : ℝ) * (300 * ddeg) ≤ ctx.subConc lo (n + 2) := by
  have htele : ∀ {x y : ℕ × Bool} {w : ℤ}, ctx.SubSpinePath lo n x y w →
      ctx.subNodeAng lo y - ctx.subNodeAng lo x ≤
        -(w : ℝ) * (Real.pi / 3) + 2 * (ctx.subConc (lo + 1) y.1 - ctx.subConc (lo + 1) x.1) := by
    intro x y w h
    induction h with
    | nil _ => simp
    | cons he _ ih =>
      have h1 := he.ineq hM hpos
      push_cast; linarith
  have ht := htele hp
  obtain ⟨A, hA⟩ := ctx.subChosenSpan_exists ⟨lo, by omega⟩ (by simpa using hpos 0 (Nat.zero_le n))
  obtain ⟨B, hB⟩ := ctx.subChosenSpan_exists ⟨lo + n, hM⟩ (hpos n le_rfl)
  have hA0 : ctx.subNodeAng lo (0, false) = A.aL := by
    dsimp only [subNodeAng]
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero, subAngleL, show lo < sz by omega,
      dite_true, hA, Option.map_some, Option.getD_some]
  have hBn : ctx.subNodeAng lo (n, true) = B.aR := by
    dsimp only [subNodeAng]
    simp only [ite_true, subAngleR, hM, dite_true, hB, Option.map_some, Option.getD_some]
  have hz : ctx.subConc (lo + 1) 0 = 0 := by
    unfold subConc; apply Finset.sum_eq_zero; intro j _; split_ifs with h; omega; rfl
  rw [hA0, hBn, hz, sub_zero] at ht
  have hsum_le : ctx.τ ⟨lo, by omega⟩ + 2 * ctx.subConc (lo + 1) n + ctx.τ ⟨lo + n + 1, by omega⟩ ≤
      2 * ctx.subConc lo (n + 2) := by
    have hsplit : ctx.subConc lo (n + 2) =
        ctx.τ ⟨lo, by omega⟩ + ctx.subConc (lo + 1) n + ctx.τ ⟨lo + n + 1, by omega⟩ := by
      classical
      unfold subConc
      let j0 : Fin (sz + 1) := ⟨lo, by omega⟩
      let j1 : Fin (sz + 1) := ⟨lo + n + 1, by omega⟩
      have heq : ∑ j : Fin (sz + 1), (if lo ≤ j.val ∧ j.val < lo + (n + 2) then ctx.τ j else 0) =
          ∑ j : Fin (sz + 1), ((if j = j0 then ctx.τ j else 0) +
            (if lo + 1 ≤ j.val ∧ j.val < lo + 1 + n then ctx.τ j else 0) +
            (if j = j1 then ctx.τ j else 0)) := by
        apply Finset.sum_congr rfl; intro j _
        by_cases hj0 : j = j0
        · subst hj0
          have h01 : j0 ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp only [j0, j1] at this; omega
          simp only [h01, ite_true, ite_false, add_zero]
          simp only [j0, le_refl, true_and, show lo < lo + (n + 2) by omega,
            show ¬ (lo + 1 ≤ lo) by omega, false_and, ite_true, ite_false, add_zero]
        · by_cases hj1 : j = j1
          · subst hj1
            simp only [hj0, ite_true, ite_false, zero_add]
            simp only [j1, show lo ≤ lo + n + 1 by omega, show lo + n + 1 < lo + (n + 2) by omega,
              show ¬ (lo + n + 1 < lo + 1 + n) by omega, and_false, and_self, ite_true, ite_false, zero_add]
          · have h1 : j.val ≠ lo := fun h => hj0 (Fin.ext h)
            have h2 : j.val ≠ lo + n + 1 := fun h => hj1 (Fin.ext h)
            simp only [hj0, hj1, ite_false, zero_add, add_zero]
            split_ifs <;> first | rfl | omega
      rw [heq, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
    have hnn0 := ctx.hτ_nn ⟨lo, by omega⟩
    have hnn1 := ctx.hτ_nn ⟨lo + n + 1, by omega⟩
    linarith
  have hpi := pi_div_three_eq_ddeg
  push_cast at ht
  rw [hpi] at ht
  linarith [A.hL_hi, B.hR_lo]

/-! ### Local trace accounting under `subConc 0 (sz + 1) < 600 * ddeg` -/

theorem sub_col_card_le_two (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (i : Fin sz) :
    (ctx.U i).card ≤ 2 := by
  by_contra h
  have h3 := ctx.sub_col3_conc (i := i) (by omega)
  rw [ctx.subConc_pair (by omega : i.val + 1 ≤ sz)] at h3
  have hle := ctx.subConc_mono (lo₁ := i.val) (len₁ := 2) (lo₂ := 0) (len₂ := sz + 1) (Nat.zero_le _) (by omega)
  linarith

theorem sub_colState_ne_st3 (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (i : ℕ) :
    ctx.subColState i ≠ .st3 := by
  unfold subColState
  by_cases h : i < sz
  · simp only [h, dite_true]
    have hle := ctx.sub_col_card_le_two hsmall ⟨i, h⟩
    split_ifs <;> first | (decide) | omega
  · simp [h]

theorem sub_colState_st2_iff (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {i : ℕ} (hi : i < sz) :
    ctx.subColState i = .st2 ↔ (ctx.U ⟨i, hi⟩).card = 2 := by
  have hle := ctx.sub_col_card_le_two hsmall ⟨i, hi⟩
  unfold subColState
  simp only [hi, dite_true]
  split_ifs <;> simp_all

theorem sub_colState_st0_iff {i : ℕ} (hi : i < sz) :
    ctx.subColState i = .st0 ↔ (ctx.U ⟨i, hi⟩).card = 0 := by
  unfold subColState
  simp only [hi, dite_true]
  split_ifs <;> simp_all

theorem sub_colState_nonempty {i : ℕ} (hi : i < sz) (h0 : ctx.subColState i ≠ .st0) :
    (ctx.U ⟨i, hi⟩).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro he
  exact h0 ((ctx.sub_colState_st0_iff hi).mpr (by rw [he]; simp))

theorem sub_colState_st1L_iff {i : ℕ} (hi : i < sz) :
    ctx.subColState i = .st1L ↔ (ctx.U ⟨i, hi⟩).card = 1 ∧ 1 ≤ i ∧ mergedApex C r (off + i) ∈ ctx.U ⟨i, hi⟩ := by
  unfold subColState; simp only [hi, dite_true]; split_ifs <;> simp_all

theorem sub_colState_st1R_iff {i : ℕ} (hi : i < sz) :
    ctx.subColState i = .st1R ↔ (ctx.U ⟨i, hi⟩).card = 1 ∧
      ¬ (1 ≤ i ∧ mergedApex C r (off + i) ∈ ctx.U ⟨i, hi⟩) ∧
      i + 1 < sz ∧ mergedApex C r (off + i + 1) ∈ ctx.U ⟨i, hi⟩ := by
  unfold subColState; simp only [hi, dite_true]; split_ifs <;> simp_all

theorem sub_colState_st1X_iff {i : ℕ} (hi : i < sz) :
    ctx.subColState i = .st1X ↔ (ctx.U ⟨i, hi⟩).card = 1 ∧
      ¬ (1 ≤ i ∧ mergedApex C r (off + i) ∈ ctx.U ⟨i, hi⟩) ∧
      ¬ (i + 1 < sz ∧ mergedApex C r (off + i + 1) ∈ ctx.U ⟨i, hi⟩) := by
  unfold subColState; simp only [hi, dite_true]; split_ifs <;> simp_all

theorem sub_consecutive_merged_ne {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 1 < sz)
    (_hL : MergedAt C r (off + i)) (hR : MergedAt C r (off + i + 1)) :
    mergedApex C r (off + i) ≠ mergedApex C r (off + i + 1) := by
  intro heq
  have hτ0 : 0 ≤ intConc C r (off + i + 1) := by
    simpa only [Nat.add_assoc] using cleanAt_conc_nonneg (ctx.hclean (i + 1) (by omega) hi2)
  have hτlt : intConc C r (off + i + 1) < Real.pi / 3 := ctx.sub_merged_conc_lt (i := ⟨i, by omega⟩) hi2 hR
  obtain ⟨_, hqR, htc⟩ := merged_coordinates (C := C) (r := r) (off + i + 1)
  have hθ : walkAngle C (deg3Idx C r) (off + i + 2) =
      walkAngle C (deg3Idx C r) (off + i + 1) - intConc C r (off + i + 1) := by
    rw [intConc_eq_walkAngle_sub]; ring
  have hrep : mergedApex C r (off + i + 1) = ivQ C r (off + i + 2) +
      uVec (walkAngle C (deg3Idx C r) (off + i + 2) + (2 * Real.pi / 3 + intConc C r (off + i + 1))) := by
    rw [htc, hqR, hθ, show walkAngle C (deg3Idx C r) (off + i + 1) - intConc C r (off + i + 1) +
      (2 * Real.pi / 3 + intConc C r (off + i + 1)) = walkAngle C (deg3Idx C r) (off + i + 1) + 2 * Real.pi / 3 by ring]; abel
  have hfar := interval_upper_q_dist_gt_one_right C r ctx.hT
    (j₁ := off + i) (j₂ := off + i + 2) (β := 2 * Real.pi / 3 + intConc C r (off + i + 1))
    (by omega) (by have := ctx.hM; omega)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  change 1 < dist (ivQ C r (off + i)) (ivQ C r (off + i + 2) +
    uVec (walkAngle C (deg3Idx C r) (off + i + 2) + (2 * Real.pi / 3 + intConc C r (off + i + 1)))) ∧ _ at hfar
  rw [← hrep, ← heq] at hfar
  exact hfar.2.1 (mergedApex_dist_left C r (off + i))

theorem sub_merged_of_mem_U {i : ℕ} (hi : i < sz) {j : ℕ} (hj : j = off + i ∨ j = off + i + 1)
    (hm : mergedApex C r j ∈ ctx.U ⟨i, hi⟩) : MergedAt C r j := by
  have hu := ctx.hU_sub ⟨i, hi⟩ hm
  refine ⟨apexUpper_mem_X hu, ?_⟩
  rw [v10Upper_eq (by omega)] at hu
  intro heq
  have hout := (Finset.mem_sdiff.mp hu).2
  apply hout
  rcases hj with rfl | rfl
  · simp [heq]
  · simp [heq]

theorem sub_merged_iff_states (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    {i : ℕ} (hi : i + 1 < sz) :
    (MergedAt C r (off + i + 1) →
      (ctx.subColState i = .st2 ∨ ctx.subColState i = .st1R) ∧
      (ctx.subColState (i + 1) = .st2 ∨ ctx.subColState (i + 1) = .st1L)) ∧
    (ctx.subColState i = .st1R → MergedAt C r (off + i + 1)) ∧
    (ctx.subColState (i + 1) = .st1L → MergedAt C r (off + i + 1)) := by
  refine ⟨fun hm => ⟨?_, ?_⟩, fun h1r => ?_, fun h1l => ?_⟩
  · have hmem := ctx.hmerge_L ⟨i, by omega⟩ hi hm
    have hpos : 0 < (ctx.U ⟨i, by omega⟩).card := Finset.card_pos.mpr ⟨_, hmem⟩
    have hle := ctx.sub_col_card_le_two hsmall ⟨i, by omega⟩
    by_cases h2 : (ctx.U ⟨i, by omega⟩).card = 2
    · exact Or.inl ((ctx.sub_colState_st2_iff hsmall (by omega)).mpr h2)
    · have h1 : (ctx.U ⟨i, by omega⟩).card = 1 := by omega
      apply Or.inr
      refine (ctx.sub_colState_st1R_iff (by omega)).mpr ⟨h1, ?_, hi, hmem⟩
      rintro ⟨hi1, hmemL⟩
      have hne := ctx.sub_consecutive_merged_ne hi1 hi
        (ctx.sub_merged_of_mem_U (by omega) (Or.inl rfl) hmemL) hm
      exact hne (Finset.card_le_one.mp h1.le _ hmemL _ hmem)
  · have hmem := ctx.hmerge_R ⟨i, by omega⟩ hi hm
    have hpos : 0 < (ctx.U ⟨i + 1, hi⟩).card := Finset.card_pos.mpr ⟨_, hmem⟩
    have hle := ctx.sub_col_card_le_two hsmall ⟨i + 1, hi⟩
    by_cases h2 : (ctx.U ⟨i + 1, hi⟩).card = 2
    · exact Or.inl ((ctx.sub_colState_st2_iff hsmall hi).mpr h2)
    · exact Or.inr ((ctx.sub_colState_st1L_iff hi).mpr ⟨by omega, by omega,
        by simpa only [Nat.add_assoc] using hmem⟩)
  · exact ctx.sub_merged_of_mem_U (by omega) (Or.inr rfl) ((ctx.sub_colState_st1R_iff (by omega)).mp h1r).2.2.2
  · have h := ((ctx.sub_colState_st1L_iff hi).mp h1l).2.2
    exact ctx.sub_merged_of_mem_U hi (Or.inl (by omega)) h

theorem sub_two_bang_le_two (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    {i : Fin sz} (hi : i.val + 1 < sz)
    (hL : ctx.subColState i.val = .st2) (hR : ctx.subColState (i.val + 1) = .st2)
    (ht : MergedAt C r (off + i.val + 1)) :
    (ctx.subMergedExternal i hi).card ≤ 2 := by
  have hle3 := (ctx.sub_mergedExternal_le_three hi ht).1
  by_contra h
  have h3 : (ctx.subMergedExternal i hi).card = 3 := by omega
  have hc := ctx.sub_two_bang_conc hi ((ctx.sub_colState_st2_iff hsmall i.isLt).mp hL)
    ((ctx.sub_colState_st2_iff hsmall hi).mp hR) ht h3
  rw [ctx.subConc_triple (by omega : i.val + 2 ≤ sz)] at hc
  have hle := ctx.subConc_mono (lo₁ := i.val) (len₁ := 3) (lo₂ := 0) (len₂ := sz + 1) (Nat.zero_le _) (by omega)
  linarith

theorem subRouteAt_exists_iff {n : ℕ} (hn : n + 1 < sz) :
    (ctx.subRouteAt n).budget.exists = true ↔ MergedAt C r (off + n + 1) := by
  classical
  unfold subRouteAt; rw [dite_eq_left hn]
  split_ifs <;> simp_all [FrozenBudget.exists] <;> split_ifs <;> rfl

theorem subRouteAt_mem_choices (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    {n : ℕ} (hn : n + 1 < sz) (s : FrozenState)
    (hprev : s.prev = ctx.subColState n)
    (hback : s.prev = .st1R → (s.prevPrev = .st2 ↔ 1 ≤ n ∧ ctx.subColState (n - 1) = .st2)) :
    ctx.subRouteAt n ∈ frozenRouteChoices s (ctx.subColState (n + 1)) := by
  classical
  have hms := ctx.sub_merged_iff_states hsmall hn
  have hslots : MergedAt C r (off + n + 1) →
      s.prev.hasR = true ∧ (ctx.subColState (n + 1)).hasL = true := fun hm => by
    obtain ⟨hL, hR⟩ := hms.1 hm
    constructor
    · rcases hL with h | h <;> simp [hprev, h, V10ColState.hasR]
    · rcases hR with h | h <;> simp [h, V10ColState.hasL]
  have hleft : ctx.subColState (n + 1) = .st1L → MergedAt C r (off + n + 1) := hms.2.2
  have hright : s.prev = .st1R → MergedAt C r (off + n + 1) := fun h => hms.2.1 (hprev.symm.trans h)
  have hne3p : s.prev ≠ .st3 := hprev ▸ ctx.sub_colState_ne_st3 hsmall n
  have hne3c : ctx.subColState (n + 1) ≠ .st3 := ctx.sub_colState_ne_st3 hsmall (n + 1)
  simp only [subRouteAt, dite_eq_left hn, ← hprev, frozenRouteChoices]
  cases hsp : s.prev <;> cases hsc : ctx.subColState (n + 1)
  all_goals simp only [hsp, hsc, V10ColState.hasR, V10ColState.hasL, V10ColState.is3,
    Bool.false_eq_true, and_false, false_and, and_true, true_and,
    ite_true, ite_false, reduceCtorEq] at hslots hleft hright hback hne3p hne3c ⊢
  all_goals try exact False.elim (hne3p rfl)
  all_goals try exact False.elim (hne3c rfl)
  all_goals split_ifs <;> simp_all

theorem subRawState_back (n : ℕ) :
    (ctx.subRawState n).prev = .st1R →
      ((ctx.subRawState n).prevPrev = .st2 ↔ 1 ≤ n ∧ ctx.subColState (n - 1) = .st2) := by
  intro _
  cases n with
  | zero => simp [subRawState, frozenInit]
  | succ k => simp [ctx.subRawState_prevPrev k]

theorem subRawBranch_spec (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    {n : ℕ} (hn : n + 1 < sz) :
    ctx.subRawBranch n ∈ frozenBranches (ctx.subRawState n) (n + 2) (ctx.subColState (n + 1)) ∧
      (ctx.subRawBranch n).route = ctx.subRouteAt n ∧
      (ctx.subRawBranch n).set60 = false := by
  classical
  have hex := exists_frozenBranch_route (ctx.subRawState n) (n + 2) (ctx.subColState (n + 1))
    (ctx.subRawState_oneXValid n)
    (ctx.subRouteAt_mem_choices hsmall hn _ (ctx.subRawState_prev n) (ctx.subRawState_back n))
  have hspec : ctx.subRawBranch n ∈ frozenBranches (ctx.subRawState n) (n + 2) (ctx.subColState (n + 1)) ∧
      (ctx.subRawBranch n).route = ctx.subRouteAt n := by
    simpa only [subRawBranch, subBranchAt, dite_eq_left hex] using Classical.choose_spec hex
  refine ⟨hspec.1, hspec.2, ?_⟩
  have hb := hspec.1; have hr := hspec.2
  have hne3c := ctx.sub_colState_ne_st3 hsmall (n + 1)
  have hne3p : (ctx.subRawState n).prev ≠ .st3 :=
    (ctx.subRawState_prev n) ▸ ctx.sub_colState_ne_st3 hsmall n
  unfold frozenBranches at hb; dsimp only at hb
  simp only [hne3c, hne3p, ite_false] at hb
  by_cases h0 : ctx.subColState (n + 1) = .st0
  · simp only [h0, ite_true, List.mem_singleton] at hb; rw [hb]
  simp only [h0, ite_false] at hb
  by_cases h22 : (ctx.subRawState n).prev = .st2 ∧ ctx.subColState (n + 1) = .st2
  · have he0 := frozenEntry_two_zero (ctx.subRawState n) (n + 2) (ctx.subRawState_oneXValid n) (Or.inl h22.1)
    simp only [h22, and_self, ite_true, he0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with hb | hb | hb
    · rw [hb]
    · rw [hb]
    · exfalso
      have hbud3 : (ctx.subRouteAt n).budget = .three := by rw [← hr, hb]; rfl
      have hp2 : ctx.subColState n = .st2 := (ctx.subRawState_prev n).symm.trans h22.1
      unfold subRouteAt at hbud3
      simp only [dite_eq_left hn, hp2, h22.2, and_self, ite_true] at hbud3
      by_cases hm : MergedAt C r (off + n + 1)
      · simp only [hm, ite_true] at hbud3
        have hle2 := ctx.sub_two_bang_le_two hsmall (i := ⟨n, by omega⟩) hn hp2 h22.2 hm
        simp only [hle2, ite_true] at hbud3
        cases hbud3
      · simp only [hm, ite_false] at hbud3
        cases hbud3
  simp only [h22, ite_false] at hb
  split_ifs at hb
  all_goals
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    first | (rw [hb]) | (rcases hb with hb | hb <;> rw [hb])

theorem subRawState_has60_false (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    {n : ℕ} (hn : n < sz) : (ctx.subRawState n).has60 = false := by
  induction n with
  | zero =>
    have hne := ctx.sub_colState_ne_st3 hsmall 0
    cases hc : ctx.subColState 0 <;> simp_all [subRawState, frozenInit, V10ColState.is3]
  | succ k ih =>
    have h60 := ih (by omega)
    have hb := (ctx.subRawBranch_spec hsmall hn).2.2
    change (frozenAdvance (ctx.subRawState k) (k + 2) (ctx.subColState (k + 1)) (ctx.subRawBranch k)).has60 = false
    unfold frozenAdvance; split_ifs <;> simp [h60, hb]

theorem subRawState_total_mono (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    {n₁ n₂ : ℕ} (h12 : n₁ ≤ n₂) (hn2 : n₂ < sz) :
    (ctx.subRawState n₁).total ≤ (ctx.subRawState n₂).total := by
  induction h12 with
  | refl => exact le_rfl
  | @step k hle ih =>
    exact le_trans (ih (by omega)) (frozenBranch_total_mono (ctx.subRawBranch_spec hsmall hn2).1)

theorem subRawState_leftBusy_mono (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    {n₁ n₂ : ℕ} (h12 : n₁ ≤ n₂) (hn2 : n₂ < sz)
    (hnb : (ctx.subRawState n₂).leftBusy = false) : (ctx.subRawState n₁).leftBusy = false := by
  induction h12 with
  | refl => exact hnb
  | @step k hle ih =>
    exact ih (by omega) (frozenBranch_busy_mono (ctx.subRawBranch_spec hsmall hn2).1 hnb)

theorem subRawState_age_lower (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    {n : ℕ} (hn : n < sz) : -1 ≤ (ctx.subRawState n).age := by
  induction n with
  | zero =>
    have hne3 := ctx.sub_colState_ne_st3 hsmall 0
    have his3 : (ctx.subColState 0).is3 = false := by
      cases hc : ctx.subColState 0 <;> simp_all [V10ColState.is3]
    simp [subRawState, frozenInit, his3]
  | succ k ih =>
    have hage_eq : (ctx.subRawState (k + 1)).age = (ctx.subRawBranch k).age := by
      change (frozenAdvance _ _ _ _).age = _; unfold frozenAdvance; split_ifs <;> rfl
    rw [hage_eq]
    exact frozenBranch_age_lower (ctx.subRawBranch_spec hsmall hn).1 (ih (by omega))

theorem subRawState_age_ge_two_lag (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    {n : ℕ} (hn : n < sz) (hage : 2 ≤ (ctx.subRawState n).age) :
    2 ≤ n ∧ (ctx.subRawState (n - 2)).total = (ctx.subRawState n).total := by
  have hstep : ∀ m, m + 1 < sz → 1 ≤ (ctx.subRawState (m + 1)).age →
      (ctx.subRawState (m + 1)).age ≤ (ctx.subRawState m).age + 1 ∧
      (ctx.subRawState m).total = (ctx.subRawState (m + 1)).total := fun m hm ha => by
    have hage_eq : (ctx.subRawState (m + 1)).age = (ctx.subRawBranch m).age := by
      change (frozenAdvance _ _ _ _).age = _; unfold frozenAdvance; split_ifs <;> rfl
    have hsp := frozenBranch_age_pos_spec (ctx.subRawBranch_spec hsmall hm).1 (hage_eq ▸ ha)
    exact ⟨hage_eq ▸ hsp.2.2, hsp.1.symm⟩
  have h0 : (ctx.subRawState 0).age = 0 := rfl
  cases n with
  | zero => omega
  | succ k =>
    have h1 := hstep k hn (by omega)
    cases k with
    | zero => omega
    | succ m =>
      have h2 := hstep m (by omega) (by omega)
      exact ⟨by omega, by rw [show m + 1 + 1 - 2 = m by omega]; omega⟩

theorem subRawState_oneX_origin (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    {n : ℕ} (hn : n < sz) (hx : 0 < (ctx.subRawState n).inOneX.val) :
    ∃ a ≤ n, 1 ≤ a ∧ ctx.subColState (a - 1) = .st2 ∧
      (∀ j, a ≤ j → j ≤ n → ctx.subColState j = .st1X) ∧
      ((ctx.subRawState n).inOneX.val = 1 → a ≤ 2) ∧
      ((ctx.subRawState n).inOneX.val = 2 → 3 ≤ a) := by
  induction n with
  | zero => simp [subRawState, frozenInit] at hx
  | succ k ih =>
    change 0 < (frozenNextOneX (ctx.subRawState k) (k + 2) (ctx.subColState (k + 1))).val at hx
    have h1x : ctx.subColState (k + 1) = .st1X := by
      by_contra hne; simp [frozenNextOneX, hne] at hx
    by_cases hm : frozenMulti (ctx.subRawState k).prev = true
    · have hp2 : ctx.subColState k = .st2 := by
        have hne3 := ctx.sub_colState_ne_st3 hsmall k
        rw [ctx.subRawState_prev k] at hm
        simp [frozenMulti, hne3] at hm; exact hm
      refine ⟨k + 1, le_rfl, by omega, by simpa using hp2,
        fun j hj1 hj2 => by have hjk : j = k + 1 := (by omega); rw [hjk]; exact h1x, ?_, ?_⟩
      · intro h1; change (frozenNextOneX _ _ _).val = 1 at h1
        simp only [frozenNextOneX, h1x, hm, ite_true] at h1
        by_cases hle : k ≤ 1
        · omega
        · simp [hle] at h1
      · intro h2; change (frozenNextOneX _ _ _).val = 2 at h2
        simp only [frozenNextOneX, h1x, hm, ite_true] at h2
        by_cases hle : k ≤ 1
        · simp [hle] at h2
        · omega
    · have hxk : 0 < (ctx.subRawState k).inOneX.val := by
        simp only [frozenNextOneX, h1x, hm, ite_true] at hx
        by_cases hpos : 0 < (ctx.subRawState k).inOneX.val
        · exact hpos
        · simp [hpos] at hx
      obtain ⟨a, ha, ha1, hst2, hall, h1, h2⟩ := ih (by omega) hxk
      have heq : (ctx.subRawState (k + 1)).inOneX = (ctx.subRawState k).inOneX := by
        change frozenNextOneX _ _ _ = _; simp [frozenNextOneX, h1x, hm]
      refine ⟨a, by omega, ha1, hst2, fun j hj1 hj2 => ?_, fun hh => h1 (heq ▸ hh), fun hh => h2 (heq ▸ hh)⟩
      by_cases hjk : j = k + 1
      · subst hjk; exact h1x
      · exact hall j hj1 (by omega)

theorem subRawState_reqNext (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    {n : ℕ} (hn : n < sz) (hr : (ctx.subRawState n).reqNext = true) :
    n + 1 < sz ∧ ctx.subColState (n + 1) = .st2 := by
  cases n with
  | zero => simp [subRawState, frozenInit] at hr
  | succ k =>
    have hb := ctx.subRawBranch_spec hsmall hn
    have hu : (ctx.subRouteAt k).uR = true := by
      rw [← hb.2.1]; change (ctx.subRawBranch k).uR = true
      rwa [← frozenBranch_reqNext hb.1]
    unfold subRouteAt at hu; rw [dite_eq_left hn] at hu
    split_ifs at hu with _ _ _ hcond
    · have hne3 := ctx.sub_colState_ne_st3 hsmall (k + 2)
      have h2 : ctx.subColState (k + 2) = .st2 := by
        have := hcond.2.2.2; simp [frozenMulti, hne3] at this; exact this
      exact ⟨hcond.2.2.1, h2⟩

/-! ### Composable-path accounting on `SubStripCtx` (`minLo`-localized) -/

omit ctx in
theorem SubSpineArc.forward {ctx : SubStripCtx C r off sz} {lo n : ℕ} {x y : ℕ × Bool} {w : ℤ}
    (h : ctx.SubSpineArc lo n x y w) : x.1 ≤ y.1 := by
  cases h <;> first | exact le_rfl | omega

omit ctx in
theorem SubSpineArc.restrict {ctx : SubStripCtx C r off sz} {lo n N : ℕ} {x y : ℕ × Bool} {w : ℤ}
    (h : ctx.SubSpineArc lo n x y w) (hN : y.1 ≤ N) : ctx.SubSpineArc lo N x y w := by
  cases h with
  | inside j _ hM => exact .inside j hN hM
  | link j _ => exact .link j hN
  | rightEscape j _ hM h2 ht he hn => exact .rightEscape j hN hM h2 ht he hn
  | leftEscape j _ hM h2 ht he hn => exact .leftEscape j hN hM h2 ht he hn
  | bridge i j hij _ => exact .bridge i j hij hN

omit ctx in
theorem SubSpinePath.forward {ctx : SubStripCtx C r off sz} {lo n : ℕ} {x y : ℕ × Bool} {w : ℤ}
    (h : ctx.SubSpinePath lo n x y w) : x.1 ≤ y.1 := by
  induction h with
  | nil => exact le_rfl
  | cons he _ ih => exact he.forward.trans ih

omit ctx in
theorem SubSpinePath.restrict {ctx : SubStripCtx C r off sz} {lo n N : ℕ} {x y : ℕ × Bool} {w : ℤ}
    (h : ctx.SubSpinePath lo n x y w) (hN : y.1 ≤ N) : ctx.SubSpinePath lo N x y w := by
  induction h with
  | nil x => exact .nil x
  | cons he ht ih => exact .cons (he.restrict (ht.forward.trans hN)) (ih hN)

def SubPath (lo j : ℕ) (atRight : Bool) (w : ℤ) : Prop :=
  ctx.SubSpinePath lo (sz - 1 - lo) (0, false) (j - lo, atRight) w

omit ctx in
theorem SubPath.carry {ctx : SubStripCtx C r off sz} {lo i j : ℕ} {k : ℤ} (h : ctx.SubPath lo i true (k + 1))
    (hlo : lo ≤ i) (hij : i < j) (hj : j < sz) : ctx.SubPath lo j false k := by
  simpa only [SubPath, add_neg_cancel_right] using
    h.appendArc (.bridge (i - lo) (j - lo) (by omega) (by omega))

omit ctx in
theorem SubPath.inside_two {ctx : SubStripCtx C r off sz} (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {lo j : ℕ} {k : ℤ}
    (h : ctx.SubPath lo j false k) (hlo : lo ≤ j) (hj : j < sz) (hs : ctx.subColState j = .st2) :
    ctx.SubPath lo j true (k + 1) := by
  have hc := (ctx.sub_colState_st2_iff hsmall hj).mp hs
  have h1 := h.appendArc (.inside (j - lo) (by omega) (by omega))
  have he : (⟨lo + (j - lo), by omega⟩ : Fin sz) = ⟨j, hj⟩ := Fin.ext (by dsimp; omega)
  simpa only [SubPath, he, hc, Nat.reduceSub, Nat.cast_one] using h1

omit ctx in
theorem SubPath.unmerged {ctx : SubStripCtx C r off sz} {lo j : ℕ} {k : ℤ} (h : ctx.SubPath lo j true k)
    (hlo : lo ≤ j) (hj : j + 1 < sz) (ht : ¬ MergedAt C r (off + j + 1)) :
    ctx.SubPath lo (j + 1) false k := by
  have h1 := h.appendArc (.link (j - lo) (by omega))
  simpa only [SubPath, show off + lo + (j - lo) + 1 = off + j + 1 by omega, ht, ite_false,
    add_zero, show j - lo + 1 = j + 1 - lo by omega] using h1

omit ctx in
theorem SubPath.inside_oneX {ctx : SubStripCtx C r off sz} {lo j : ℕ} {k : ℤ} (h : ctx.SubPath lo j false k)
    (hlo : lo ≤ j) (hj : j < sz) (hs : ctx.subColState j = .st1X) :
    ctx.SubPath lo j true k := by
  have hc := ((ctx.sub_colState_st1X_iff hj).mp hs).1
  have h1 := h.appendArc (.inside (j - lo) (by omega) (by omega))
  have he : (⟨lo + (j - lo), by omega⟩ : Fin sz) = ⟨j, hj⟩ := Fin.ext (by dsimp; omega)
  simpa only [SubPath, he, hc, Nat.sub_self, Nat.cast_zero, add_zero] using h1

omit ctx in
theorem SubPath.right_escape {ctx : SubStripCtx C r off sz} (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {lo j : ℕ} {k : ℤ}
    (h : ctx.SubPath lo j true k) (hlo : lo ≤ j) (hj : j + 2 < sz)
    (hR : ctx.subColState (j + 2) = .st2) (ht : MergedAt C r (off + j + 2))
    (he : (ctx.subMergedExternal ⟨j + 1, by omega⟩ hj).card = 3)
    (hn : dist (mergedApex C r (off + j + 2)) (ctx.subRightPoint j) ≠ 1) :
    ctx.SubPath lo (j + 2) true (k + 1) := by
  have h2 := (ctx.sub_colState_st2_iff hsmall hj).mp hR
  have hlo_j : lo + (j - lo) = j := by omega
  have h1 := h.appendArc (.rightEscape (j - lo) (by omega) (by omega)
    (by simp only [hlo_j]; exact h2)
    (by simpa only [show off + lo + (j - lo) + 2 = off + j + 2 by omega] using ht)
    (by simp only [hlo_j]; exact he)
    (by simpa only [show off + lo + (j - lo) + 2 = off + j + 2 by omega, hlo_j] using hn))
  simpa only [SubPath, show j - lo + 2 = j + 2 - lo by omega] using h1

omit ctx in
theorem SubPath.left_escape {ctx : SubStripCtx C r off sz} (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {lo j : ℕ} {k : ℤ}
    (h : ctx.SubPath lo j false k) (hlo : lo ≤ j) (hj : j + 2 < sz)
    (hL : ctx.subColState j = .st2) (ht : MergedAt C r (off + j + 1))
    (he : (ctx.subMergedExternal ⟨j, by omega⟩ (show j + 1 < sz by omega)).card = 3)
    (hn : dist (mergedApex C r (off + j + 1)) (ctx.subLeftPoint (j + 2)) ≠ 1) :
    ctx.SubPath lo (j + 2) false (k + 1) := by
  have h2 := (ctx.sub_colState_st2_iff hsmall (by omega)).mp hL
  have hlo_j : lo + (j - lo) = j := by omega
  have h1 := h.appendArc (.leftEscape (j - lo) (by omega) (by omega)
    (by simp only [hlo_j]; exact h2)
    (by simpa only [show off + lo + (j - lo) + 1 = off + j + 1 by omega] using ht)
    (by simp only [hlo_j]; exact he)
    (by simpa only [show off + lo + (j - lo) + 1 = off + j + 1 by omega, hlo_j] using hn))
  simpa only [SubPath, show j - lo + 2 = j + 2 - lo by omega] using h1

/-- Active positive-component witness inside `SubStripCtx` (no `.st3`, no `has60`). -/
structure SubActivePaths (minLo n : ℕ) (s : FrozenState) where
  lo : ℕ
  last : ℕ
  hmin : minLo ≤ lo
  hlo : lo ≤ last
  hlast : last ≤ n
  hpos : ∀ j, lo ≤ j → j ≤ n → (hj : j < sz) → (ctx.U ⟨j, hj⟩).Nonempty
  hmulti : ctx.subColState last = .st2
  hlastMulti : ∀ j, last < j → j ≤ n → ctx.subColState j ≠ .st2
  rightPath : ctx.SubPath lo last true ((s.rTele : ℤ) + 1)
  leftPath : ((s.prev = .st2 ∧ s.atR.val ≠ 1) ∨
    (s.prev = .st1L ∧ s.prevPrev = .st2 ∧ s.reqNext = false ∧ s.atR.val ≠ 2)) →
      ctx.SubPath lo last false (s.rTele : ℤ)
  oneXPath : 0 < s.inOneX.val → ctx.SubPath lo n true ((s.rTele : ℤ) + 1)

def subWin (lo len : ℕ) : Finset (Fin (sz + 1)) :=
  Finset.univ.filter (fun j : Fin (sz + 1) => lo ≤ j.val ∧ j.val < lo + len)

theorem sum_subWin (lo len : ℕ) :
    ∑ j ∈ subWin (sz := sz) lo len, ctx.τ j = ctx.subConc lo len := by
  unfold subWin subConc; rw [Finset.sum_filter]

omit ctx in
theorem SubActivePaths.credit {ctx : SubStripCtx C r off sz} {minLo n : ℕ} {s : FrozenState} (hn : n < sz)
    (A : ctx.SubActivePaths minLo n s) :
    (s.rTele : ℝ) * (300 * ddeg) ≤ ∑ j ∈ subWin (sz := sz) A.lo (n - A.lo + 2), ctx.τ j := by
  have hlo := A.hlo; have hlast := A.hlast
  have hres := A.rightPath.restrict (N := A.last - A.lo) le_rfl
  have hc := hres.conc_bound (by omega) (fun j hj => A.hpos (A.lo + j) (by omega) (by omega) (by omega))
  rw [ctx.sum_subWin]
  exact le_trans hc (ctx.subConc_mono le_rfl (by omega))

/-- Parameterized (`minLo`-localized) composable-path accounting on `SubStripCtx`. -/
inductive SubPathAccounting (minLo n : ℕ) (s : FrozenState) : Prop where
  | idle (S : Finset (Fin (sz + 1)))
      (credit : (s.rClosed : ℝ) * (300 * ddeg) ≤ ∑ j ∈ S, ctx.τ j)
      (support : ∀ j ∈ S, minLo ≤ j.val ∧ j.val < n + 1)
      (tele : s.rTele = 0) (sixty : s.has60 = false)
      (current : frozenMulti s.prev = false)
      (previous : s.prev ≠ .st0 → frozenMulti s.prevPrev = false)
      (oneX : s.inOneX = 0) (req : s.reqNext = false) (cursor : s.atR = 0) :
      SubPathAccounting minLo n s
  | active (S : Finset (Fin (sz + 1)))
      (credit : (s.rClosed : ℝ) * (300 * ddeg) ≤ ∑ j ∈ S, ctx.τ j)
      (A : ctx.SubActivePaths minLo n s)
      (support : ∀ j ∈ S, minLo ≤ j.val ∧ j.val < A.lo)
      (sixty : s.has60 = false) :
      SubPathAccounting minLo n s

omit ctx in
theorem SubPathAccounting.totalCredit {ctx : SubStripCtx C r off sz} {minLo n : ℕ} {s : FrozenState} (hn : n < sz)
    (h : ctx.SubPathAccounting minLo n s) :
    ∃ S : Finset (Fin (sz + 1)),
      (s.total : ℝ) * (300 * ddeg) ≤ ∑ j ∈ S, ctx.τ j ∧
      ∀ j ∈ S, minLo ≤ j.val ∧ j.val < n + 2 := by
  classical
  cases h with
  | idle S hc hs hk h60 _ _ _ _ _ =>
    exact ⟨S, by simpa [FrozenState.total, runDefect, hk, h60] using hc,
      fun j hj => ⟨(hs j hj).1, by have := (hs j hj).2; omega⟩⟩
  | active S hc A hs h60 =>
    have ha := A.credit hn
    have hdisj : Disjoint S (subWin (sz := sz) A.lo (n - A.lo + 2)) :=
      Finset.disjoint_left.mpr fun j hj hw => by
        have := (hs j hj).2; have := (Finset.mem_filter.mp hw).2.1; omega
    refine ⟨S ∪ subWin (sz := sz) A.lo (n - A.lo + 2), ?_, ?_⟩
    · rw [Finset.sum_union hdisj]
      have htot : (s.total : ℝ) = (s.rClosed : ℝ) + (s.rTele : ℝ) := by
        simp [FrozenState.total, runDefect, h60]
      rw [htot]; linarith
    · intro j hj
      have hmin := A.hmin; have hlo := A.hlo; have hlast := A.hlast
      rcases Finset.mem_union.mp hj with hj | hj
      · have := hs j hj; exact ⟨this.1, by omega⟩
      · have := (Finset.mem_filter.mp hj).2; exact ⟨by omega, by omega⟩

theorem SubActivePaths.start (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    {minLo n : ℕ} {s : FrozenState} (hn : n < sz) (hmin : minLo ≤ n)
    (hp : s.prev = ctx.subColState n) (h2 : ctx.subColState n = .st2)
    (hk : s.rTele = 0) (hx : s.inOneX = 0) :
    ∃ A : ctx.SubActivePaths minLo n s, A.lo = n := by
  have hpos : (ctx.U ⟨n, hn⟩).Nonempty :=
    Finset.card_pos.mp (by rw [(ctx.sub_colState_st2_iff hsmall hn).mp h2]; omega)
  refine ⟨{
    lo := n, last := n, hmin := hmin, hlo := le_rfl, hlast := le_rfl
    hpos := fun j hj1 hj2 _ => by have hjn : j = n := (by omega); subst hjn; exact hpos
    hmulti := h2, hlastMulti := fun _ h1 h2 => by omega
    rightPath := by
      have hn0 : ctx.SubPath n n false 0 := by simpa [SubPath] using SubSpinePath.nil (0, false)
      simpa [hk] using hn0.inside_two hsmall le_rfl hn h2
    leftPath := fun _ => by simpa [SubPath, hk] using SubSpinePath.nil (0, false)
    oneXPath := fun hh => by simp [hx] at hh }, rfl⟩

theorem SubPathAccounting.step (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    {minLo n : ℕ} (hn : n + 1 < sz) (hmin : minLo ≤ n + 1)
    (h : ctx.SubPathAccounting minLo n (ctx.subRawState n)) :
    ctx.SubPathAccounting minLo (n + 1) (ctx.subRawState (n + 1)) := by
  classical
  set s := ctx.subRawState n
  set c := ctx.subColState (n + 1)
  set b := ctx.subRawBranch n
  have hbr : b ∈ frozenBranches s (n + 2) c ∧ b.route = ctx.subRouteAt n ∧ b.set60 = false :=
    ctx.subRawBranch_spec hsmall hn
  have hprev : s.prev = ctx.subColState n := ctx.subRawState_prev n
  have hne3c : c ≠ .st3 := ctx.sub_colState_ne_st3 hsmall (n + 1)
  have hne3p : s.prev ≠ .st3 := hprev ▸ ctx.sub_colState_ne_st3 hsmall n
  have h60' : (ctx.subRawState (n + 1)).has60 = false := ctx.subRawState_has60_false hsmall hn
  have hms := ctx.sub_merged_iff_states hsmall hn
  by_cases hc0 : c = .st0
  · obtain ⟨S, hc, hs⟩ := h.totalCredit (by omega)
    have hreq : b.reqNext = false := by
      have := hbr.1; simp [frozenBranches, hc0] at this; rw [this]
    refine .idle S ?_ hs
      (by change (frozenAdvance s (n + 2) c b).rTele = 0; simp [frozenAdvance, hc0])
      h60'
      (by simp [ctx.subRawState_prev (n + 1), show ctx.subColState (n + 1) = .st0 from hc0, frozenMulti])
      (fun hne => absurd (by simp [ctx.subRawState_prev (n + 1), show ctx.subColState (n + 1) = .st0 from hc0]) hne)
      (by change frozenNextOneX s (n + 2) c = 0; simp [frozenNextOneX, hc0])
      hreq
      (by change (frozenAdvance s (n + 2) c b).atR = 0; simp [frozenAdvance, hc0])
    change ((frozenAdvance s (n + 2) c b).rClosed : ℝ) * (300 * ddeg) ≤ _
    simpa [frozenAdvance, hc0] using hc
  cases h with
  | idle S hc hs hk h60 hcur hpp hx hreq hat =>
    have ht : s.prev = .st1R → b.budget.exists = true := fun h1r => by
      have hm := hms.2.1 (hprev.symm.trans h1r)
      have hb' : b.budget = (ctx.subRouteAt n).budget := congrArg V10Route.budget hbr.2.1
      rw [hb']; exact (ctx.subRouteAt_exists_iff hn).mpr hm
    obtain ⟨hadd, _, hreq', hat', hnx⟩ := frozenBranch_before_multi hc0 hcur hpp hx hreq hat hbr.1 ht
    have hadd0 : b.addTele = 0 := by simpa [hne3c] using hadd
    have hcl' : (ctx.subRawState (n + 1)).rClosed = s.rClosed := by
      change (frozenAdvance s (n + 2) c b).rClosed = _; simp [frozenAdvance, hc0]
    have htl' : (ctx.subRawState (n + 1)).rTele = 0 := by
      change (frozenAdvance s (n + 2) c b).rTele = 0; simp [frozenAdvance, hc0, hk, hadd0]
    by_cases hc2 : c = .st2
    · obtain ⟨A, hAlo⟩ := SubActivePaths.start ctx hsmall hn hmin (ctx.subRawState_prev (n + 1)) hc2 htl'
        (by change frozenNextOneX _ _ _ = 0; exact hnx)
      exact .active S (by rw [hcl']; exact hc) A (by rw [hAlo]; exact hs) h60'
    · refine .idle S (by rw [hcl']; exact hc) (fun j hj => ⟨(hs j hj).1, by have := (hs j hj).2; omega⟩)
        htl' h60' (by simp [ctx.subRawState_prev (n + 1), frozenMulti,
          show ctx.subColState (n + 1) ≠ .st2 from hc2, show ctx.subColState (n + 1) ≠ .st3 from hne3c])
        (fun _ => by change frozenMulti s.prev = false; exact hcur)
        (by change frozenNextOneX _ _ _ = 0; exact hnx)
        (by change b.reqNext = false; exact hreq')
        (by change (frozenAdvance s (n + 2) c b).atR = 0; simp [frozenAdvance, hc0]; exact hat')
  | active S hc A hs h60 =>
    have hcl' : (ctx.subRawState (n + 1)).rClosed = s.rClosed := by
      change (frozenAdvance s (n + 2) c b).rClosed = _; simp [frozenAdvance, hc0]
    by_cases hc2 : c = .st2
    · -- Multi-upper step (`c = .st2`, `s.prev ≠ .st3`, no `2!!`)
      have hnx : (ctx.subRawState (n + 1)).inOneX = 0 := by
        change frozenNextOneX s (n + 2) c = 0; simp [frozenNextOneX, hc2]
      have hpos' : ∀ j, A.lo ≤ j → j ≤ n + 1 → (hj : j < sz) → (ctx.U ⟨j, hj⟩).Nonempty := fun j hj1 hj2 hj' => by
        by_cases hj : j = n + 1
        · subst hj; exact ctx.sub_colState_nonempty hn hc0
        · exact A.hpos j hj1 (by omega) hj'
      have hlo := A.hlo; have hlast := A.hlast
      have hlast_eq : ctx.subColState n = .st2 → A.last = n := fun h2 => by
        by_contra hne; exact A.hlastMulti n (by omega) le_rfl h2
      have hlast_prev : 1 ≤ n → ctx.subColState n ≠ .st2 → ctx.subColState (n - 1) = .st2 →
          A.last = n - 1 := fun hn1 hne h2 => by
        have hne1 : A.last ≠ n := fun he => hne (he ▸ A.hmulti)
        by_contra hne2; exact A.hlastMulti (n - 1) (by omega) (by omega) h2
      have hmk : ctx.SubPath A.lo (n + 1) true (((ctx.subRawState (n + 1)).rTele : ℤ) + 1) →
          ((ctx.subRawState (n + 1)).atR.val ≠ 1 →
            ctx.SubPath A.lo (n + 1) false ((ctx.subRawState (n + 1)).rTele : ℤ)) →
          ctx.SubPathAccounting minLo (n + 1) (ctx.subRawState (n + 1)) := fun hr hl =>
        .active S (by rw [hcl']; exact hc) {
          lo := A.lo, last := n + 1, hmin := A.hmin, hlo := by omega, hlast := le_rfl
          hpos := hpos', hmulti := hc2, hlastMulti := fun _ h1 h2 => by omega
          rightPath := hr
          leftPath := fun hh => by
            rcases hh with hh | hh
            · exact hl hh.2
            · rw [ctx.subRawState_prev (n + 1), show ctx.subColState (n + 1) = .st2 from hc2] at hh; cases hh.1
          oneXPath := fun hh => by simp [hnx] at hh } hs h60'
      have hcarry : b.addTele = 0 →
          ctx.SubPathAccounting minLo (n + 1) (ctx.subRawState (n + 1)) := fun ha0 => by
        have htl : (ctx.subRawState (n + 1)).rTele = s.rTele := by
          change (frozenAdvance s (n + 2) c b).rTele = s.rTele; simp [frozenAdvance, hc0, ha0]
        have hlp := A.rightPath.carry hlo (by omega) hn
        exact hmk (by simpa only [htl] using hlp.inside_two hsmall (by omega) hn hc2)
          (fun _ => by simpa only [htl] using hlp)
      have hbr' := hbr.1
      unfold frozenBranches at hbr'; dsimp only at hbr'
      simp only [hc2, hne3p, reduceCtorEq, ite_false] at hbr'
      by_cases hp2 : s.prev = .st2
      · have he0 : (frozenEntry s (n + 2) .st2).add = 0 :=
          frozenEntry_two_zero s (n + 2) (ctx.subRawState_oneXValid n) (Or.inl hp2)
        simp only [hp2, and_self, ite_true, he0, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hbr'
        rcases hbr' with hbr' | hbr' | hbr'
        · exact hcarry (by rw [hbr'])
        · have htl : (ctx.subRawState (n + 1)).rTele = s.rTele + 1 := by
            change (frozenAdvance s (n + 2) c b).rTele = _; simp [frozenAdvance, hc0, hbr']
          have hnm : ¬ MergedAt C r (off + n + 1) := fun hm => by
            have hb' : (ctx.subRouteAt n).budget.exists = true := (ctx.subRouteAt_exists_iff hn).mpr hm
            rw [← hbr.2.1, hbr'] at hb'; simp [FrozenBudget.exists, FrozenBranch.route] at hb'
          have hl : A.last = n := hlast_eq (hprev.symm.trans hp2)
          have hlp := (hl ▸ A.rightPath).unmerged (by omega) hn hnm
          exact hmk (by simpa only [htl, Nat.cast_add, Nat.cast_one] using hlp.inside_two hsmall (by omega) hn hc2)
            (fun _ => by simpa only [htl, Nat.cast_add, Nat.cast_one] using hlp)
        · exfalso; have h6 := hbr.2.2; rw [hbr'] at h6; cases h6
      simp only [hp2, false_and, ite_false] at hbr'
      by_cases hp1r : s.prev = .st1R
      · have he0 : (frozenEntry s (n + 2) .st2).add = 0 :=
          frozenEntry_two_zero s (n + 2) (ctx.subRawState_oneXValid n) (Or.inr hp1r)
        simp only [hp1r, and_self, ite_true, he0] at hbr'
        by_cases hpp : s.prevPrev = .st2
        · simp only [hpp, ite_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hbr'
          rcases hbr' with hbr' | hbr'
          · exact hcarry (by rw [hbr'])
          · have htl : (ctx.subRawState (n + 1)).rTele = s.rTele + 1 := by
              change (frozenAdvance s (n + 2) c b).rTele = _; simp [frozenAdvance, hc0, hbr']
            have hat1 : (ctx.subRawState (n + 1)).atR.val = 1 := by
              change (frozenAdvance s (n + 2) c b).atR.val = 1; simp [frozenAdvance, hc0, hbr']
            obtain ⟨hn1, hpm⟩ := (ctx.subRawState_back n hp1r).mp hpp
            have hl : A.last = n - 1 := hlast_prev hn1 (by rw [← hprev, hp1r]; decide) hpm
            have hm := hms.2.1 (hprev.symm.trans hp1r)
            have hus : (ctx.subRouteAt n).uS = false := by rw [← hbr.2.1, hbr']; rfl
            have hle3 := (ctx.sub_mergedExternal_le_three (i := ⟨n, by omega⟩) hn hm).1
            have hnot : ¬ ((ctx.subMergedExternal ⟨n, by omega⟩ hn).card ≤ 2 ∨
                dist (mergedApex C r (off + n + 1)) (ctx.subRightPoint (n - 1)) = 1) := by
              unfold subRouteAt at hus
              simp only [dite_eq_left hn, hm, hprev.symm.trans hp1r,
                show ctx.subColState (n + 1) = .st2 from hc2, hn1, hpm, and_self,
                reduceCtorEq, false_and, ite_false, ite_true] at hus
              simpa only [decide_eq_false_iff_not] using hus
            have hre := (hl ▸ A.rightPath).right_escape hsmall (by omega) (by omega)
              (by simpa only [show n - 1 + 2 = n + 1 by omega] using hc2)
              (by simpa only [show off + (n - 1) + 2 = off + n + 1 by omega] using hm)
              (by simp only [show n - 1 + 1 = n by omega]; omega)
              (by simpa only [show off + (n - 1) + 2 = off + n + 1 by omega] using fun hh => hnot (Or.inr hh))
            exact hmk (by simpa only [htl, show n - 1 + 2 = n + 1 by omega, Nat.cast_add, Nat.cast_one] using hre)
              (fun hne => absurd hat1 hne)
        · simp only [hpp, ite_false, List.mem_singleton] at hbr'
          exact hcarry (by rw [hbr'])
      simp only [hp1r, false_and, ite_false, List.mem_singleton] at hbr'
      by_cases h1x : 0 < s.inOneX.val
      · have htl : (ctx.subRawState (n + 1)).rTele = s.rTele + 1 := by
          change (frozenAdvance s (n + 2) c b).rTele = _
          simp [frozenAdvance, hbr', frozenEntry, h1x, hc2, frozenMulti]
        have hp1x : s.prev = .st1X := ctx.subRawState_oneXValid n h1x
        have hnm : ¬ MergedAt C r (off + n + 1) := fun hm => by
          rcases (hms.1 hm).1 with h | h <;> rw [← hprev, hp1x] at h <;> cases h
        have hlp := (A.oneXPath h1x).unmerged (by omega) hn hnm
        exact hmk (by simpa only [htl, Nat.cast_add, Nat.cast_one] using hlp.inside_two hsmall (by omega) hn hc2)
          (fun _ => by simpa only [htl, Nat.cast_add, Nat.cast_one] using hlp)
      · by_cases h1l : s.reqNext = false ∧ s.prevPrev = .st2 ∧ s.prev = .st1L ∧ s.atR.val ≠ 2
        · have htl : (ctx.subRawState (n + 1)).rTele = s.rTele + 1 := by
            change (frozenAdvance s (n + 2) c b).rTele = _
            simp [frozenAdvance, hbr', frozenEntry, h1x, h1l.1, h1l.2.1, h1l.2.2.1,
              h1l.2.2.2, hc2, frozenMulti]
          have hn1 : 1 ≤ n := by
            cases n with
            | zero => simp [s, subRawState, frozenInit] at h1l
            | succ _ => omega
          have hpm : ctx.subColState (n - 1) = .st2 := by
            cases n with
            | zero => omega
            | succ k => exact (ctx.subRawState_prevPrev k).symm.trans h1l.2.1
          have hl : A.last = n - 1 := hlast_prev hn1 (by rw [← hprev, h1l.2.2.1]; decide) hpm
          have hm : MergedAt C r (off + (n - 1) + 1) := by
            have hm0 := (ctx.sub_merged_iff_states hsmall (i := n - 1) (by omega)).2.2
            exact hm0 (by simpa only [show n - 1 + 1 = n by omega] using hprev.symm.trans h1l.2.2.1)
          have hur : (ctx.subRouteAt (n - 1)).uR = false := by
            cases n with
            | zero => omega
            | succ k =>
              have hbk := ctx.subRawBranch_spec hsmall (by omega : k + 1 < sz)
              simp only [Nat.add_sub_cancel]
              rw [← hbk.2.1]; change (ctx.subRawBranch k).uR = false
              rw [← frozenBranch_reqNext hbk.1]; exact h1l.1
          have hle3 := (ctx.sub_mergedExternal_le_three (i := ⟨n - 1, by omega⟩) (by dsimp; omega) hm).1
          have hnot : ¬ ((ctx.subMergedExternal ⟨n - 1, by omega⟩ (by dsimp; omega)).card ≤ 2 ∨
              dist (mergedApex C r (off + (n - 1) + 1)) (ctx.subLeftPoint (n + 1)) = 1) := by
            unfold subRouteAt at hur
            simp only [dite_eq_left (show n - 1 + 1 < sz by omega), hm, hpm,
              show ctx.subColState (n - 1 + 1) = .st1L by simpa [show n - 1 + 1 = n by omega] using hprev.symm.trans h1l.2.2.1,
              show n - 1 + 2 = n + 1 by omega, hn, show ctx.subColState (n + 1) = .st2 from hc2, frozenMulti,
              and_self, true_and, or_false, reduceCtorEq, false_and, decide_true,
              ite_false, ite_true] at hur
            simpa only [decide_eq_false_iff_not] using hur
          have hlp := (hl ▸ A.leftPath (Or.inr ⟨h1l.2.2.1, h1l.2.1, h1l.1, h1l.2.2.2⟩)).left_escape
            hsmall (by omega) (by omega) hpm hm (by omega)
            (fun hh => hnot (Or.inr (by simpa only [show n - 1 + 2 = n + 1 by omega] using hh)))
          exact hmk (by simpa only [htl, show n - 1 + 2 = n + 1 by omega, Nat.cast_add, Nat.cast_one] using
              hlp.inside_two hsmall (by omega) (by omega) (by simpa [show n - 1 + 2 = n + 1 by omega] using hc2))
            (fun _ => by simpa only [htl, show n - 1 + 2 = n + 1 by omega, Nat.cast_add, Nat.cast_one] using hlp)
        · apply hcarry
          rw [hbr']
          unfold frozenEntry
          have hn1x : ¬ (0 < s.inOneX ∧ frozenMulti .st2 = true) := fun hh => h1x hh.1
          have hn1l : ¬ (s.reqNext = false ∧ s.prevPrev = .st2 ∧ s.prev = .st1L ∧
              frozenMulti .st2 = true ∧ s.atR.val ≠ 2) := fun hh =>
            h1l ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.2⟩
          simp [hn1x, hn1l]
    · -- Quiet positive singleton step (`c ≠ .st0`, `c ≠ .st2`, `c ≠ .st3`)
      have hmu : frozenMulti c = false := by simp [frozenMulti, hc2, hne3c]
      obtain ⟨hadd, _, hcursor, _⟩ := frozenBranch_quiet hc0 hmu hbr.1 (fun h3 => absurd h3 hne3p)
      have htl' : (ctx.subRawState (n + 1)).rTele = s.rTele := by
        change (frozenAdvance s (n + 2) c b).rTele = _
        have hadd' : b.addTele = 0 := hadd
        simp [frozenAdvance, hc0, hadd']
      refine .active S (by rw [hcl']; exact hc) {
        lo := A.lo, last := A.last, hmin := A.hmin, hlo := A.hlo, hlast := by have := A.hlast; omega
        hpos := fun j hj1 hj2 hj' => by
          by_cases hj : j = n + 1
          · subst hj; exact ctx.sub_colState_nonempty hn hc0
          · exact A.hpos j hj1 (by omega) hj'
        hmulti := A.hmulti
        hlastMulti := fun j hj1 hj2 => by
          by_cases hj : j = n + 1
          · subst hj; exact hc2
          · exact A.hlastMulti j hj1 (by omega)
        rightPath := by simpa only [htl'] using A.rightPath
        leftPath := fun hh => by
          rw [htl']
          rcases hh with hh | hh
          · rw [ctx.subRawState_prev (n + 1)] at hh; exact absurd hh.1 hc2
          · rw [ctx.subRawState_prev (n + 1)] at hh
            have hreq : b.reqNext = false := hh.2.2.1
            have hat : b.atR.val ≠ 2 := by
              have hhat : (frozenAdvance s (n + 2) c b).atR.val ≠ 2 := hh.2.2.2
              simpa only [frozenAdvance, hc0, ite_false] using hhat
            exact A.leftPath (Or.inl ⟨hh.2.1, hcursor hh.1 hh.2.1 hreq hat⟩)
        oneXPath := fun hx' => by
          rw [htl']
          change 0 < (frozenNextOneX s (n + 2) c).val at hx'
          have hc1x : c = .st1X := by by_contra hne; simp [frozenNextOneX, hne] at hx'
          have hnm : ¬ MergedAt C r (off + n + 1) := fun hm => by
            rcases (hms.1 hm).2 with h | h <;>
              rw [show ctx.subColState (n + 1) = .st1X from hc1x] at h <;> cases h
          have hAlo := A.hlo; have hAlast := A.hlast
          have hp_n : ctx.SubPath A.lo n true ((s.rTele : ℤ) + 1) := by
            by_cases hpm : frozenMulti s.prev = true
            · have hp2 : ctx.subColState n = .st2 := by
                rw [hprev] at hpm; simp [frozenMulti, ctx.sub_colState_ne_st3 hsmall n] at hpm; exact hpm
              have hl : A.last = n := by
                by_contra hne; exact A.hlastMulti n (by omega) le_rfl hp2
              have hR := A.rightPath
              generalize A.lo = lo at hR ⊢
              rw [← hl]; exact hR
            · have hx0 : 0 < s.inOneX.val := by
                simp only [frozenNextOneX, hc1x, hpm, ite_true] at hx'
                exact hx'
              exact A.oneXPath hx0
          exact (hp_n.unmerged (by omega) hn hnm).inside_oneX (by omega) hn hc1x } hs h60'

theorem sub_raw_path_accounting (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    {n : ℕ} (hn : n < sz) : ctx.SubPathAccounting 0 n (ctx.subRawState n) := by
  induction n with
  | zero =>
    have h60 := ctx.subRawState_has60_false hsmall hn
    by_cases h2 : ctx.subColState 0 = .st2
    · obtain ⟨A, _⟩ := SubActivePaths.start ctx hsmall hn le_rfl (ctx.subRawState_prev 0) h2
        (by simp [subRawState, frozenInit, h2]) rfl
      exact .active ∅ (by simp [subRawState, frozenInit]) A (by simp) h60
    · refine .idle ∅ (by simp [subRawState, frozenInit]) (by simp)
        (by simp [subRawState, frozenInit, ctx.sub_colState_ne_st3 hsmall 0]) h60
        (by simp [subRawState, frozenInit, frozenMulti, h2, ctx.sub_colState_ne_st3 hsmall 0])
        (by simp [subRawState, frozenInit, frozenMulti]) rfl rfl rfl
  | succ k ih =>
    exact SubPathAccounting.step ctx hsmall hn (Nat.zero_le _) (ih (by omega))

theorem sub_raw_total_le_one (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    {n : ℕ} (hn : n < sz) : (ctx.subRawState n).total ≤ 1 := by
  obtain ⟨S, hc, _⟩ := (ctx.sub_raw_path_accounting hsmall hn).totalCredit hn
  have hle : ∑ j ∈ S, ctx.τ j ≤ ctx.subConc 0 (sz + 1) := by
    rw [← ctx.sum_subWin]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.zero_le _, by omega⟩)
      (fun j _ _ => ctx.hτ_nn j)
  by_contra h2
  have hge : (2 : ℝ) * (300 * ddeg) ≤ ((ctx.subRawState n).total : ℝ) * (300 * ddeg) := by
    have : (2 : ℝ) ≤ (ctx.subRawState n).total := by exact_mod_cast (show 2 ≤ (ctx.subRawState n).total by omega)
    nlinarith [ddeg_pos]
  linarith

private theorem sub_raw_accounting_ge2_run (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    {n₁ n₂ : ℕ} (hn1 : 1 ≤ n₁) (h12 : n₁ ≤ n₂) (hn2 : n₂ < sz)
    (h : ctx.SubPathAccounting 2 n₁ (ctx.subRawState n₁)) :
    ctx.SubPathAccounting 2 n₂ (ctx.subRawState n₂) := by
  induction h12 with
  | refl => exact h
  | @step k hle ih =>
    have hk : n₁ ≤ k := hle
    have hks : k + 1 < sz := hn2
    exact SubPathAccounting.step ctx hsmall hks (by omega) (ih (by omega))

private theorem sub_raw_accounting_ge2_start_zero (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    {a : ℕ} (ha : 2 ≤ a) (haM : a < sz) (h2 : ctx.subColState a = .st2)
    (hz : (ctx.subRawState a).total = 0) :
    ctx.SubPathAccounting 2 a (ctx.subRawState a) := by
  have hrc : (ctx.subRawState a).rClosed = 0 := by simp [FrozenState.total] at hz; omega
  have hrt : (ctx.subRawState a).rTele = 0 := by
    have h60 := ctx.subRawState_has60_false hsmall haM
    simp [FrozenState.total, runDefect, h60] at hz; omega
  have hx : (ctx.subRawState a).inOneX = 0 := by
    by_contra hne
    have hv := ctx.subRawState_oneXValid a (Nat.pos_of_ne_zero fun h0 => hne (Fin.ext h0))
    rw [ctx.subRawState_prev a, h2] at hv; cases hv
  obtain ⟨A, _⟩ := SubActivePaths.start ctx hsmall haM ha (ctx.subRawState_prev a) h2 hrt hx
  exact .active ∅ (by simp [hrc]) A (by simp) (ctx.subRawState_has60_false hsmall haM)

private theorem sub_raw_first_defect_ge2 (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    {n : ℕ} (hn : n + 1 < sz) (hz : (ctx.subRawState n).total = 0)
    (hpos : 0 < (ctx.subRawState (n + 1)).total) (hnb : (ctx.subRawState (n + 1)).leftBusy = false) :
    ctx.SubPathAccounting 2 (n + 1) (ctx.subRawState (n + 1)) := by
  set s := ctx.subRawState n
  set c := ctx.subColState (n + 1)
  set b := ctx.subRawBranch n
  have hbr : b ∈ frozenBranches s (n + 2) c ∧ b.route = ctx.subRouteAt n ∧ b.set60 = false :=
    ctx.subRawBranch_spec hsmall hn
  have hrc : s.rClosed = 0 := by simp [FrozenState.total] at hz; omega
  have h60 : s.has60 = false := ctx.subRawState_has60_false hsmall (by omega : n < sz)
  have hrt : s.rTele = 0 := by simp [FrozenState.total, runDefect, h60] at hz; omega
  have hne3c : c ≠ .st3 := ctx.sub_colState_ne_st3 hsmall (n + 1)
  have hne3p : s.prev ≠ .st3 := (ctx.subRawState_prev n) ▸ ctx.sub_colState_ne_st3 hsmall n
  have hc2 : c = .st2 := by
    by_contra hnc2
    by_cases hc0 : c = .st0
    · change 0 < (frozenAdvance s (n + 2) c b).total at hpos
      simp [frozenAdvance, FrozenState.total, runDefect, hc0, hrc, hrt, h60] at hpos
    · have hmu : frozenMulti c = false := by simp [frozenMulti, hnc2, hne3c]
      obtain ⟨hadd, _, _, _⟩ := frozenBranch_quiet hc0 hmu hbr.1 (fun h3 => absurd h3 hne3p)
      change 0 < (frozenAdvance s (n + 2) c b).total at hpos
      have hadd' : b.addTele = 0 := hadd
      have hset' : b.set60 = false := hbr.2.2
      simp [frozenAdvance, FrozenState.total, runDefect, hc0, hrc, hrt, h60, hadd', hset'] at hpos
  have hnb_b : b.busy = false := by
    change (frozenAdvance s (n + 2) c b).leftBusy = false at hnb
    simp only [frozenAdvance, hc2, reduceCtorEq, ite_false] at hnb
    exact hnb
  -- Case 1: `0 < s.inOneX.val`
  by_cases hx : 0 < s.inOneX.val
  · have hne1 : s.inOneX.val ≠ 1 := fun h1 => by
      have he : (frozenEntry s (n + 2) c).busy = true := by
        unfold frozenEntry; simp [hc2, frozenMulti, h1]
      exact Bool.false_ne_true (hnb_b.symm.trans (frozenBranch_busy_of_entry_busy hbr.1 he))
    obtain ⟨a, ha, ha1, hst2, _, _, h2⟩ := ctx.subRawState_oneX_origin hsmall (by omega) hx
    have ha3 : 3 ≤ a := h2 (show s.inOneX.val = 2 by have := s.inOneX.isLt; omega)
    have hza : (ctx.subRawState (a - 1)).total = 0 := by
      have hm := ctx.subRawState_total_mono hsmall (n₁ := a - 1) (n₂ := n) (by omega) (by omega)
      have hz' : (ctx.subRawState n).total = 0 := hz; omega
    exact ctx.sub_raw_accounting_ge2_run hsmall (by omega) (by omega) hn
      (ctx.sub_raw_accounting_ge2_start_zero hsmall (by omega) (by omega) hst2 hza)
  have hx0 : s.inOneX = 0 := Fin.ext (by omega)
  -- Case 2: `s.prev = .st2`
  by_cases hp2 : s.prev = .st2
  · have hn2 : 2 ≤ n := by
      by_contra hlt
      have he0 := frozenEntry_two_zero s (n + 2) (ctx.subRawState_oneXValid n) (Or.inl hp2)
      have hb := hbr.1; unfold frozenBranches at hb; dsimp only at hb
      simp only [hc2, hp2, and_self, reduceCtorEq, ite_false, ite_true, he0,
        show n + 2 < 4 by omega, decide_true, Bool.or_true,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with hb | hb | hb
      · change 0 < (frozenAdvance s (n + 2) c b).total at hpos
        simp [frozenAdvance, FrozenState.total, runDefect, hc2, hrc, hrt, h60, hb] at hpos
      · rw [hb] at hnb_b; cases hnb_b
      · rw [hb] at hnb_b; cases hnb_b
    exact ctx.sub_raw_accounting_ge2_run hsmall (by omega) (by omega) hn
      (ctx.sub_raw_accounting_ge2_start_zero hsmall hn2 (by omega) ((ctx.subRawState_prev n).symm.trans hp2) hz)
  -- Case 3: `(2, 1L, 2)` or `(2, 1R, 2)`
  have hn3 : 3 ≤ n := by
    by_contra hlt
    have hb := hbr.1; unfold frozenBranches at hb; dsimp only at hb
    simp only [hc2, hne3p, hp2, false_and, reduceCtorEq, ite_false] at hb
    by_cases h1r : s.prev = .st1R
    · have he0 := frozenEntry_two_zero s (n + 2) (ctx.subRawState_oneXValid n) (Or.inr h1r)
      simp only [h1r, and_self, ite_true, he0] at hb
      by_cases hpp : s.prevPrev = .st2
      · simp only [hpp, ite_true, show n + 2 < 5 by omega, decide_true, Bool.or_true,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with hb | hb
        · change 0 < (frozenAdvance s (n + 2) c b).total at hpos
          simp [frozenAdvance, FrozenState.total, runDefect, hc2, hrc, hrt, h60, hb] at hpos
        · rw [hb] at hnb_b; cases hnb_b
      · simp only [hpp, ite_false, List.mem_singleton] at hb
        change 0 < (frozenAdvance s (n + 2) c b).total at hpos
        simp [frozenAdvance, FrozenState.total, runDefect, hc2, hrc, hrt, h60, hb] at hpos
    · simp only [h1r, false_and, ite_false, List.mem_singleton] at hb
      by_cases h1l : s.reqNext = false ∧ s.prevPrev = .st2 ∧ s.prev = .st1L ∧ s.atR.val ≠ 2
      · have he : (frozenEntry s (n + 2) .st2).busy = true := by
          unfold frozenEntry; simp [hx0, h1l.1, h1l.2.1, h1l.2.2.1, h1l.2.2.2, frozenMulti, show n + 2 < 5 by omega]
        exact Bool.false_ne_true (hnb_b.symm.trans (by rw [hb]; exact he))
      · have he0 : (frozenEntry s (n + 2) .st2).add = 0 := by
          unfold frozenEntry
          have hn1x : ¬ (0 < s.inOneX ∧ frozenMulti .st2 = true) := fun hh => by rw [hx0] at hh; exact absurd hh.1 (lt_irrefl _)
          have hn1l : ¬ (s.reqNext = false ∧ s.prevPrev = .st2 ∧ s.prev = .st1L ∧
              frozenMulti .st2 = true ∧ s.atR.val ≠ 2) := fun hh => h1l ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.2⟩
          simp [hn1x, hn1l]
        change 0 < (frozenAdvance s (n + 2) c b).total at hpos
        simp [frozenAdvance, FrozenState.total, runDefect, hc2, hrc, hrt, h60, hb, he0] at hpos
  have hpp2 : s.prevPrev = .st2 := by
    by_contra hne
    have hb := hbr.1; unfold frozenBranches at hb; dsimp only at hb
    simp only [hc2, hne3p, hp2, false_and, reduceCtorEq, ite_false] at hb
    by_cases h1r : s.prev = .st1R
    · have he0 := frozenEntry_two_zero s (n + 2) (ctx.subRawState_oneXValid n) (Or.inr h1r)
      simp only [h1r, and_self, ite_true, hne, ite_false, List.mem_singleton] at hb
      change 0 < (frozenAdvance s (n + 2) c b).total at hpos
      simp [frozenAdvance, FrozenState.total, runDefect, hc2, hrc, hrt, h60, hb, he0] at hpos
    · simp only [h1r, false_and, ite_false, List.mem_singleton] at hb
      have he0 : (frozenEntry s (n + 2) .st2).add = 0 := by
        unfold frozenEntry; simp [hx0, hne]
      change 0 < (frozenAdvance s (n + 2) c b).total at hpos
      simp [frozenAdvance, FrozenState.total, runDefect, hc2, hrc, hrt, h60, hb, he0] at hpos
  have hst2_prev : ctx.subColState (n - 1) = .st2 := by
    cases n with
    | zero => omega
    | succ k => exact (ctx.subRawState_prevPrev k).symm.trans hpp2
  have hzn : (ctx.subRawState (n - 1)).total = 0 := by
    have hm := ctx.subRawState_total_mono hsmall (n₁ := n - 1) (n₂ := n) (by omega) (by omega)
    have hz' : (ctx.subRawState n).total = 0 := hz; omega
  exact ctx.sub_raw_accounting_ge2_run hsmall (by omega) (by omega) hn
    (ctx.sub_raw_accounting_ge2_start_zero hsmall (by omega) (by omega) hst2_prev hzn)

theorem sub_raw_leftFree_accounting (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    {n : ℕ} (hn : n < sz) (hnb : (ctx.subRawState n).leftBusy = false) :
    (ctx.subRawState n).total = 0 ∨ ctx.SubPathAccounting 2 n (ctx.subRawState n) := by
  induction n with
  | zero =>
    left; have h60 := ctx.subRawState_has60_false hsmall hn
    have hne3 := ctx.sub_colState_ne_st3 hsmall 0
    simp [subRawState, frozenInit, FrozenState.total, runDefect, hne3,
      show (ctx.subColState 0).is3 = false by cases hc : ctx.subColState 0 <;> simp_all [V10ColState.is3]]
  | succ k ih =>
    have hnb0 := frozenBranch_busy_mono (ctx.subRawBranch_spec hsmall hn).1 hnb
    rcases ih (by omega) hnb0 with hz | hA
    · by_cases hz' : (ctx.subRawState (k + 1)).total = 0
      · exact Or.inl hz'
      · exact Or.inr (ctx.sub_raw_first_defect_ge2 hsmall hn hz (by omega) hnb)
    · right
      have hk1 : 1 ≤ k := by
        by_contra h0
        have : k = 0 := by omega
        subst this
        have h2 : ctx.subColState 0 = .st2 := by simpa [subRawState, frozenInit] using hnb0
        cases hA with
        | idle _ _ _ _ _ hcur _ _ _ _ => simp [subRawState, frozenInit, frozenMulti, h2] at hcur
        | active _ _ A _ _ => have := A.hmin; have := A.hlo; have := A.hlast; omega
      exact ctx.sub_raw_accounting_ge2_run hsmall hk1 (by omega) hn hA

/-- Unified localized credit for any `SubStripCtx` with `subConc 0 (sz + 1) < 600 * ddeg`
and `(subRawState (sz - 1)).total = 1`, avoiding both active free flanks. -/
theorem sub_raw_credit (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) (hM : 1 ≤ sz)
    (htot : (ctx.subRawState (sz - 1)).total = 1) :
    let s := ctx.subRawState (sz - 1)
    ∃ S : Finset (Fin (sz + 1)),
      (300 : ℝ) * ddeg ≤ ∑ j ∈ S, ctx.τ j ∧
      ∀ j ∈ S, (s.leftFree sz = true → 2 ≤ j.val) ∧ (s.rightFree sz = true → j.val < sz - 1) := by
  dsimp only
  set s := ctx.subRawState (sz - 1)
  have hsupp : ∀ n, n < sz → (ctx.subRawState n).total = 1 →
      (s.leftFree sz = true → (ctx.subRawState n).leftBusy = false) →
      ∃ S : Finset (Fin (sz + 1)),
        (300 : ℝ) * ddeg ≤ ∑ j ∈ S, ctx.τ j ∧
        ∀ j ∈ S, (s.leftFree sz = true → 2 ≤ j.val) ∧ j.val < n + 2 := by
    intro n hn ht hlf_b
    by_cases hlf : s.leftFree sz = true
    · rcases ctx.sub_raw_leftFree_accounting hsmall hn (hlf_b hlf) with h0 | hA
      · omega
      · obtain ⟨S, hc, hs⟩ := hA.totalCredit hn
        rw [ht, Nat.cast_one, one_mul] at hc
        exact ⟨S, hc, fun j hj => ⟨fun _ => (hs j hj).1, (hs j hj).2⟩⟩
    · obtain ⟨S, hc, hs⟩ := (ctx.sub_raw_path_accounting hsmall hn).totalCredit hn
      rw [ht, Nat.cast_one, one_mul] at hc
      exact ⟨S, hc, fun j hj => ⟨fun h => absurd h hlf, (hs j hj).2⟩⟩
  by_cases hrf : s.rightFree sz = true
  · have hage : 2 ≤ s.age := by
      have h := hrf
      simp only [FrozenState.rightFree, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, htot, one_ne_zero, false_or] at h
      exact h.2
    obtain ⟨hn2, hlag⟩ := ctx.subRawState_age_ge_two_lag hsmall (by omega : sz - 1 < sz) hage
    obtain ⟨S, hc, hs⟩ := hsupp (sz - 3) (by omega)
      (by rw [show sz - 3 = sz - 1 - 2 by omega, hlag, htot])
      (fun hlf => ctx.subRawState_leftBusy_mono hsmall (n₁ := sz - 3) (n₂ := sz - 1) (by omega) (by omega)
        (by simp only [FrozenState.leftFree, Bool.and_eq_true, Bool.not_eq_true'] at hlf; exact hlf.2))
    exact ⟨S, hc, fun j hj => ⟨(hs j hj).1, fun _ => by have := (hs j hj).2; omega⟩⟩
  · obtain ⟨S, hc, hs⟩ := hsupp (sz - 1) (by omega) htot
      (fun hlf => by simp only [FrozenState.leftFree, Bool.and_eq_true, Bool.not_eq_true'] at hlf; exact hlf.2)
    exact ⟨S, hc, fun j hj => ⟨(hs j hj).1, fun h => absurd h hrf⟩⟩

/-- Exact `|2` step inside `SubStripCtx` (`col k = .st2`, `col (k+1) = .st2`, unmerged). -/
def SubIsPipe2Step (k : ℕ) : Prop :=
  k + 1 < sz ∧ ctx.subColState k = .st2 ∧ ctx.subColState (k + 1) = .st2 ∧
    ¬ MergedAt C r (off + k + 1)

omit ctx in
theorem SubIsPipe2Step.conc {ctx : SubStripCtx C r off sz} (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {k : ℕ}
    (hp : ctx.SubIsPipe2Step k) :
    Real.arccos (5 / 6) ≤ ctx.τ ⟨k, by have := hp.1; omega⟩ +
      ctx.τ ⟨k + 1, by have := hp.1; omega⟩ + ctx.τ ⟨k + 2, by have := hp.1; omega⟩ :=
  (ctx.sub_freePair_conc (i := ⟨k, by have := hp.1; omega⟩) hp.1
    ((ctx.sub_colState_st2_iff hsmall (by have := hp.1; omega)).mp hp.2.1).ge
    ((ctx.sub_colState_st2_iff hsmall hp.1).mp hp.2.2.1).ge hp.2.2.2).1

/-- Any `total = 0 → 1` jump inside `SubStripCtx` has a unique defect step `k`, with
`age ≤ 0` at `k + 1` and linear age growth afterwards. -/
theorem sub_exists_defect_jump (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    {n : ℕ} (hn : n < sz) (htot : (ctx.subRawState n).total = 1) :
    ∃ k < n, (ctx.subRawState k).total = 0 ∧ (ctx.subRawState (k + 1)).total = 1 ∧
      (∀ m, k + 1 ≤ m → m ≤ n → (ctx.subRawState m).age ≤ ((m - (k + 1) : ℕ) : ℤ)) := by
  have hz0 : (ctx.subRawState 0).total = 0 := by
    have hne3 := ctx.sub_colState_ne_st3 hsmall 0
    simp [subRawState, frozenInit, FrozenState.total, runDefect, hne3,
      show (ctx.subColState 0).is3 = false by cases hc : ctx.subColState 0 <;> simp_all [V10ColState.is3]]
  have hjump : ∀ m ≤ n, 0 < (ctx.subRawState m).total →
      ∃ k < m, (ctx.subRawState k).total = 0 ∧ (ctx.subRawState (k + 1)).total = 1 := by
    intro m; induction m with
    | zero => intro _ hp; omega
    | succ m ih =>
      intro hm hp
      by_cases h0 : (ctx.subRawState m).total = 0
      · have hle := ctx.sub_raw_total_le_one hsmall (by omega : m + 1 < sz)
        exact ⟨m, by omega, h0, by omega⟩
      · obtain ⟨k, hk, h1, h2⟩ := ih (by omega) (by omega)
        exact ⟨k, by omega, h1, h2⟩
  obtain ⟨k, hk, h0, h1⟩ := hjump n le_rfl (by omega)
  refine ⟨k, hk, h0, h1, fun m hkm hmn => ?_⟩
  have hage0 : (ctx.subRawState (k + 1)).age ≤ 0 := by
    by_contra hgt
    have hage_eq : (ctx.subRawState (k + 1)).age = (ctx.subRawBranch k).age := by
      change (frozenAdvance _ _ _ _).age = _; unfold frozenAdvance; split_ifs <;> rfl
    have hpos : 1 ≤ (ctx.subRawBranch k).age := by omega
    have hsame := (frozenBranch_age_pos_spec (ctx.subRawBranch_spec hsmall (by omega : k + 1 < sz)).1 hpos).2.1
    omega
  induction hkm with
  | refl => simpa using hage0
  | @step j hle ih =>
    have hjtot : (ctx.subRawState j).total = 1 := by
      have hge := ctx.subRawState_total_mono hsmall hle (by omega)
      have hle1 := ctx.sub_raw_total_le_one hsmall (by omega : j < sz)
      omega
    have hage_eq : (ctx.subRawState (j + 1)).age = (ctx.subRawBranch j).age := by
      change (frozenAdvance _ _ _ _).age = _; unfold frozenAdvance; split_ifs <;> rfl
    have hst := frozenBranch_age_step (ctx.subRawBranch_spec hsmall (by omega : j + 1 < sz)).1
      (ctx.subRawState_age_lower hsmall (by omega)) hjtot
    have hih := ih (by omega)
    have hle' : k + 1 ≤ j := hle
    change (ctx.subRawState (j + 1)).age ≤ ((j + 1 - (k + 1) : ℕ) : ℤ)
    rw [hage_eq]; omega

/-- Localized `SubIsPipe2Step` extraction: at an unmerged `(2, 2)` jump `k`, `total = 1`,
`age = 0`, and `leftBusy` stays false if `k ≥ 2` and `leftBusy` was false at `k`. -/
theorem sub_pipe2_jump_age_eq (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    {k : ℕ} (hk : k + 1 < sz) (h0 : (ctx.subRawState k).total = 0)
    (hp : ctx.SubIsPipe2Step k) :
    (ctx.subRawState (k + 1)).total = 1 ∧ (ctx.subRawState (k + 1)).age = 0 ∧
    (k ≥ 2 → (ctx.subRawState k).leftBusy = false → (ctx.subRawState (k + 1)).leftBusy = false) := by
  have hbr := ctx.subRawBranch_spec hsmall hk
  have hrc : (ctx.subRawState k).rClosed = 0 := by simp [FrozenState.total] at h0; omega
  have h60 := ctx.subRawState_has60_false hsmall (by omega : k < sz)
  have hrt : (ctx.subRawState k).rTele = 0 := by simp [FrozenState.total, runDefect, h60] at h0; omega
  have hp2 : (ctx.subRawState k).prev = .st2 := (ctx.subRawState_prev k).trans hp.2.1
  have he0 := frozenEntry_two_zero (ctx.subRawState k) (k + 2) (ctx.subRawState_oneXValid k) (Or.inl hp2)
  have hnm : (ctx.subRouteAt k).budget = .absent := by
    unfold subRouteAt; simp [dite_eq_left hk, hp.2.2.2]
  have hb := hbr.1; unfold frozenBranches at hb; dsimp only at hb
  simp only [hp2, hp.2.2.1, and_self, reduceCtorEq, ite_false, ite_true, he0,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  let bExp : FrozenBranch :=
    { budget := .absent, addTele := 1, age := 0,
      busy := ((frozenEntry (ctx.subRawState k) (k + 2) .st2).busy || decide (k + 2 < 4)) }
  have hEq : ctx.subBranchAt k (ctx.subRawState k) = bExp := by
    change ctx.subRawBranch k = bExp
    rcases hb with hb | hb | hb
    · exfalso; have := congrArg V10Route.budget hbr.2.1; change (ctx.subRawBranch k).budget = _ at this
      rw [hb, hnm] at this; cases this
    · simpa only [bExp] using hb
    · exfalso; have := congrArg V10Route.budget hbr.2.1; change (ctx.subRawBranch k).budget = _ at this
      rw [hb, hnm] at this; cases this
  refine ⟨?_, ?_, fun hk2 hnb => ?_⟩
  · change (frozenAdvance _ _ _ _).total = 1
    simp [frozenAdvance, FrozenState.total, runDefect, hp.2.2.1, hrc, hrt, h60, hEq, bExp]
  · change (frozenAdvance _ _ _ _).age = 0
    simp [frozenAdvance, hp.2.2.1, hEq, bExp]
  · have heb : (frozenEntry (ctx.subRawState k) (k + 2) .st2).busy = false := by
      have hx0 : (ctx.subRawState k).inOneX = 0 := by
        by_contra hne
        have hv := ctx.subRawState_oneXValid k (Nat.pos_of_ne_zero fun hz => hne (Fin.ext hz))
        rw [hp2] at hv; cases hv
      unfold frozenEntry; simp [hx0, hp2, hnb]
    change (frozenAdvance _ _ _ _).leftBusy = false
    simp [frozenAdvance, hp.2.2.1, hEq, bExp, heb, show ¬ (k + 2 < 4) by omega]

end SubStripCtx

/-! ### Five concrete `SubStripCtx` constructors (pure clean, `m5i` L/R, `mnti` L/R) -/

/-- Local merged-apex upper membership and degree-6 flank witnesses needing ONLY
`intTEff ≤ 5π/6`, `CleanAt C r m`, and `isTriEdge` at `m` and `m + 1` (NO `CleanStrip`!). -/
theorem local_merged_geom (hT : intTEff C r ≤ 5 * Real.pi / 6) {m : ℕ}
    (hm : 1 ≤ m) (hend : m + 3 ≤ intLen C r)
    (htriL : isTriEdge M.X C (intVert C r m)) (htriR : isTriEdge M.X C (intVert C r (m + 1)))
    (hc : CleanAt C r m) (ht : MergedAt C r m) :
    mergedApex C r m ∈ v10Upper C r m ∧
    mergedApex C r m ∈ v10Upper C r (m + 1) ∧
    ((unitNbs M.X (mergedApex C r m)).card = 6 →
      (∃ u ∈ v10Upper C r m, u ∈ unitNbs M.X (mergedApex C r m) ∧ u ≠ mergedApex C r m) ∧
      (∃ v ∈ v10Upper C r (m + 1), v ∈ unitNbs M.X (mergedApex C r m) ∧ v ≠ mergedApex C r m)) := by
  classical
  have hτ0 := cleanAt_conc_nonneg hc
  have hτlt : intConc C r m < Real.pi / 3 := local_merged_conc_lt hT hm hend hc ht
  have hrepL : mergedApex C r m = ivQ C r m + uVec (walkAngle C (deg3Idx C r) m + (Real.pi / 3 - intConc C r m)) := by
    have hqR := qInt_eq_add_uVec_left (edge_uVec_eq C (deg3Idx C r) (m + 1))
    change ivQ C r (m + 1) = ivP C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + Real.pi / 3) at hqR
    have hθ := intConc_eq_walkAngle_sub C r m
    unfold mergedApex; rw [hqR, show walkAngle C (deg3Idx C r) (m + 1) + Real.pi / 3 =
      walkAngle C (deg3Idx C r) m + (Real.pi / 3 - intConc C r m) by linarith]; abel
  have hrepR : mergedApex C r m = ivQ C r (m + 1) + uVec (walkAngle C (deg3Idx C r) (m + 1) + (2 * Real.pi / 3 + intConc C r m)) := by
    have hqL := qInt_eq_add_uVec_right (edge_uVec_eq C (deg3Idx C r) m)
    change ivQ C r m = ivP C r (m + 1) + uVec (walkAngle C (deg3Idx C r) m + 2 * Real.pi / 3) at hqL
    have hθ := intConc_eq_walkAngle_sub C r m
    unfold mergedApex; rw [hqL, show walkAngle C (deg3Idx C r) m + 2 * Real.pi / 3 =
      walkAngle C (deg3Idx C r) (m + 1) + (2 * Real.pi / 3 + intConc C r m) by linarith]; abel
  have hαL : 0 < Real.pi / 3 - intConc C r m ∧ Real.pi / 3 - intConc C r m < Real.pi := by
    have := Real.pi_pos; constructor <;> linarith
  have hβR : 0 < 2 * Real.pi / 3 + intConc C r m ∧ 2 * Real.pi / 3 + intConc C r m < Real.pi := by
    have := Real.pi_pos; constructor <;> linarith
  have hne_qR : mergedApex C r m ≠ ivQ C r (m + 1) := fun h => by
    have := mergedApex_dist_right C r m; rw [h, dist_self] at this; norm_num at this
  have hfar_pm : dist (ivP C r m) (mergedApex C r m) ≠ 1 ∧ ivP C r m ≠ mergedApex C r m := by
    have h := interval_upper_p_dist_gt_one_right C r hT (j₁ := m) (j₂ := m + 1) le_rfl (by omega) hβR.1.le hβR.2
    rw [← hrepR] at h; exact ⟨h.2.1, h.2.2⟩
  have hfar_pm1 : dist (ivP C r (m + 1)) (mergedApex C r m) ≠ 1 ∧ ivP C r (m + 1) ≠ mergedApex C r m := by
    refine ⟨fun hd => ?_, ht.2.symm⟩
    have hmem : mergedApex C r m ∈ unitNbs M.X (ivP C r (m + 1)) := Finset.mem_filter.mpr ⟨ht.1, hd⟩
    have hn4 := (OuterChordBridge.deg4_tri_tri_unitNbs C (intVert C r (m + 1)) hc.1
      (by rw [prev_intVert_succ]; exact hc.2.2) hc.2.1).2.2.2.2.2.2.2
    rw [prev_intVert_succ, next_intVert] at hn4; rw [hn4] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact hfar_pm.2 h.symm
    · have h2 := interval_upper_p_dist_gt_one_left C r hT (j₁ := m) (j₂ := m + 2) le_rfl (by omega) hαL.1 hαL.2.le
      rw [← hrepL] at h2; exact h2.2.2 h
    · have := mergedApex_dist_left C r m; rw [h, dist_self] at this; norm_num at this
    · exact hne_qR h
  have hfar_qm1 : dist (ivQ C r (m - 1)) (mergedApex C r m) ≠ 1 ∧ ivQ C r (m - 1) ≠ mergedApex C r m := by
    have h := interval_upper_q_dist_gt_one_right C r hT (j₁ := m - 1) (j₂ := m + 1)
      (by omega) (by omega) hβR.1 hβR.2
    rw [← hrepR] at h
    exact ⟨h.2.1, h.2.2⟩
  have hfar_pm2 : dist (mergedApex C r m) (ivP C r (m + 2)) ≠ 1 ∧ mergedApex C r m ≠ ivP C r (m + 2) := by
    have h := interval_upper_p_dist_gt_one_left C r hT (j₁ := m) (j₂ := m + 2) le_rfl (by omega) hαL.1 hαL.2.le
    rw [← hrepL] at h; exact ⟨h.2.1, h.2.2⟩
  have hfar_qm2 : dist (mergedApex C r m) (ivQ C r (m + 2)) ≠ 1 ∧ mergedApex C r m ≠ ivQ C r (m + 2) := by
    have h := interval_upper_q_dist_gt_one_left C r hT (j₁ := m) (j₂ := m + 2) le_rfl (by omega) hαL.1 hαL.2
    rw [← hrepL] at h; exact ⟨h.2.1, h.2.2⟩
  have hmemL : mergedApex C r m ∈ v10Upper C r m := by
    rw [v10Upper_eq hm]
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨ht.1, mergedApex_dist_left C r m⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hfar_pm.2.symm, hfar_pm1.2.symm, hfar_qm1.2.symm, hne_qR⟩
  have hmemR : mergedApex C r m ∈ v10Upper C r (m + 1) := by
    rw [v10Upper_eq (by omega)]
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨ht.1, mergedApex_dist_right C r m⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Nat.add_sub_cancel]
    exact ⟨hfar_pm1.2.symm, hfar_pm2.2, fun h => by have := mergedApex_dist_left C r m; rw [h, dist_self] at this; norm_num at this, hfar_qm2.2⟩
  refine ⟨hmemL, hmemR, fun h6 => ⟨?_, ?_⟩⟩
  · have hq : ivQ C r m ∈ unitNbs M.X (mergedApex C r m) :=
      Finset.mem_filter.mpr ⟨ivQ_mem_X C r htriL, by rw [dist_comm]; exact mergedApex_dist_left C r m⟩
    obtain ⟨x, y, hxt, hyt, hxq, hyq, hxy, _⟩ := unit_deg6_hexagon_rigidity M.hX hq h6
    have hcls : ∀ u, u ∈ unitNbs M.X (mergedApex C r m) → u ∈ unitNbs M.X (ivQ C r m) →
        u = ivQ C r (m + 1) ∨ u ∈ v10Upper C r m := fun u hut huq => by
      by_cases he : u = ivQ C r (m + 1)
      · exact Or.inl he
      apply Or.inr; rw [v10Upper_eq hm]; refine Finset.mem_sdiff.mpr ⟨huq, ?_⟩
      have hd := (Finset.mem_filter.mp hut).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hfar_pm.1 (by rw [h, dist_comm] at hd; exact hd),
        fun h => hfar_pm1.1 (by rw [h, dist_comm] at hd; exact hd),
        fun h => hfar_qm1.1 (by rw [h, dist_comm] at hd; exact hd), he⟩
    have hne_t : ∀ u, u ∈ unitNbs M.X (mergedApex C r m) → u ≠ mergedApex C r m := fun u hu he => by
      have hd := (Finset.mem_filter.mp hu).2; rw [he, dist_self] at hd; norm_num at hd
    rcases hcls x hxt hxq with hx | hx
    · rcases hcls y hyt hyq with hy | hy
      · exact False.elim (hxy (hx.trans hy.symm))
      · exact ⟨y, hy, hyt, hne_t y hyt⟩
    · exact ⟨x, hx, hxt, hne_t x hxt⟩
  · have hq : ivQ C r (m + 1) ∈ unitNbs M.X (mergedApex C r m) :=
      Finset.mem_filter.mpr ⟨ivQ_mem_X C r htriR, by rw [dist_comm]; exact mergedApex_dist_right C r m⟩
    obtain ⟨x, y, hxt, hyt, hxq, hyq, hxy, _⟩ := unit_deg6_hexagon_rigidity M.hX hq h6
    have hcls : ∀ u, u ∈ unitNbs M.X (mergedApex C r m) → u ∈ unitNbs M.X (ivQ C r (m + 1)) →
        u = ivQ C r m ∨ u ∈ v10Upper C r (m + 1) := fun u hut huq => by
      by_cases he : u = ivQ C r m
      · exact Or.inl he
      apply Or.inr; rw [v10Upper_eq (by omega)]; refine Finset.mem_sdiff.mpr ⟨huq, ?_⟩
      have hd := (Finset.mem_filter.mp hut).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Nat.add_sub_cancel]
      exact ⟨fun h => hfar_pm1.1 (by rw [h, dist_comm] at hd; exact hd),
        fun h => hfar_pm2.1 (by rw [h] at hd; exact hd), he,
        fun h => hfar_qm2.1 (by rw [h] at hd; exact hd)⟩
    have hne_t : ∀ u, u ∈ unitNbs M.X (mergedApex C r m) → u ≠ mergedApex C r m := fun u hu he => by
      have hd := (Finset.mem_filter.mp hu).2; rw [he, dist_self] at hd; norm_num at hd
    rcases hcls x hxt hxq with hx | hx
    · rcases hcls y hyt hyq with hy | hy
      · exact False.elim (hxy (hx.trans hy.symm))
      · exact ⟨y, hy, hyt, hne_t y hyt⟩
    · exact ⟨x, hx, hxt, hne_t x hxt⟩

/-- 1. Pure shifted clean window `[off .. off + sz]` (`A5`, `Ant`, `m5e`, `mnte`, `ch2B` suffix). -/
noncomputable def SubStripCtx.ofCleanWin (hT : intTEff C r ≤ 5 * Real.pi / 6) {off sz : ℕ}
    (hM : off + sz + 2 ≤ intLen C r)
    (hclean : ∀ j, j ≤ sz → CleanAt C r (off + j)) : SubStripCtx C r off sz where
  hT := hT
  hM := hM
  htri := fun i hi => (hclean i (by omega)).2.1
  hclean := fun i hi1 hi2 => hclean i (by omega)
  τ := fun i => intConc C r (off + i.val)
  hτ_nn := fun i => cleanAt_conc_nonneg (hclean i.val (by omega))
  hτ_le := fun _ => le_rfl
  hτ_eq := fun _ _ _ => rfl
  U := fun i => v10Upper C r (off + i.val + 1)
  hU_sub := fun _ => Finset.Subset.rfl
  hU_sector := fun i w hw => by
    rw [v10Upper_succ] at hw
    obtain ⟨α, hr, h0, hpi, hlo, hhi⟩ := apexUpper_sector (hclean i.val (by omega))
      (by simpa only [Nat.add_assoc] using hclean (i.val + 1) (by omega)) w hw
    exact ⟨α, hr, h0.le, hpi.le, by simpa only [Nat.add_assoc] using hlo, hhi⟩
  hmerge_L := fun i hi hm => (local_merged_geom hT (by omega) (by omega)
    (hclean i.val (by omega)).2.1 (by simpa only [Nat.add_assoc] using (hclean (i.val + 1) (by omega)).2.1)
    (hclean (i.val + 1) (by omega)) hm).1
  hmerge_R := fun i hi hm => by
    simpa only [Nat.add_assoc] using (local_merged_geom hT (by omega) (by omega)
      (hclean i.val (by omega)).2.1 (by simpa only [Nat.add_assoc] using (hclean (i.val + 1) (by omega)).2.1)
      (hclean (i.val + 1) (by omega)) hm).2.1
  hdeg6_L := fun i hi hm h6 => ((local_merged_geom hT (by omega) (by omega)
    (hclean i.val (by omega)).2.1 (by simpa only [Nat.add_assoc] using (hclean (i.val + 1) (by omega)).2.1)
    (hclean (i.val + 1) (by omega)) hm).2.2 h6).1
  hdeg6_R := fun i hi hm h6 => by
    simpa only [Nat.add_assoc] using ((local_merged_geom hT (by omega) (by omega)
      (hclean i.val (by omega)).2.1 (by simpa only [Nat.add_assoc] using (hclean (i.val + 1) (by omega)).2.1)
      (hclean (i.val + 1) (by omega)) hm).2.2 h6).2

/-- Opaque constructor for `SubStripCtx.ofCleanWin`: prevents `whnf`/`isDefEq` from unfolding
heavy geometric proof terms inside `SubStripCtx.ofCleanWin`. -/
theorem SubStripCtx.exists_ofCleanWin (hT : intTEff C r ≤ 5 * Real.pi / 6) {off sz : ℕ}
    (hM : off + sz + 2 ≤ intLen C r)
    (hclean : ∀ j, j ≤ sz → CleanAt C r (off + j)) :
    ∃ ctx : SubStripCtx C r off sz,
      (∀ j : Fin (sz + 1), ctx.τ j = intConc C r (off + j.val)) ∧
      (∀ i : Fin sz, ctx.U i = v10Upper C r (off + i.val + 1)) :=
  ⟨SubStripCtx.ofCleanWin hT hM hclean, fun _ => rfl, fun _ => rfl⟩

theorem m5_corner_gaps {L4 : ℕ} {u5 : Plane} (d : OuterV10CornerCompose.M5CornerData C r L4 u5) :
    0 ≤ mid5GapL C r (L4 + 1) u5 ∧ 0 ≤ mid5GapR C r (L4 + 1) u5 ∧
      mid5GapL C r (L4 + 1) u5 + mid5GapR C r (L4 + 1) u5 + Real.pi / 3 = intConc C r L4 := by
  obtain ⟨_, hlo, hhi⟩ := OuterV10CornerCompose.m5_corner_sector d
  rw [mid5GapL_succ, mid5GapR_succ, intConc_eq_walkAngle_sub]
  exact ⟨by linarith, by linarith, by ring⟩

/-- 2. Left sub-strip `[0 .. L4]` before an interior degree-5 corner (`m5i`, `m = L4`). -/
noncomputable def SubStripCtx.ofMid5Left (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {L4 : ℕ} {u5 : Plane} (hL4 : 1 ≤ L4)
    (d : OuterV10CornerCompose.M5CornerData C r L4 u5)
    (hclean : ∀ j, j < L4 → CleanAt C r j) : SubStripCtx C r 0 L4 where
  hT := hT
  hM := by have := d.hlen; omega
  htri := fun i hi => by simpa using (hclean i hi).2.1
  hclean := fun i _ hi2 => by simpa using hclean i hi2
  τ := fun i => if i.val < L4 then intConc C r i.val else mid5GapL C r (L4 + 1) u5
  hτ_nn := fun i => by split_ifs with h; exact cleanAt_conc_nonneg (hclean i.val h); exact (m5_corner_gaps d).1
  hτ_le := fun i => by
    simp only [Nat.zero_add]
    split_ifs with h
    · exact le_rfl
    · have hi : i.val = L4 := by omega
      rw [hi]; have hg := m5_corner_gaps d; linarith [hg.2.1, hg.2.2, Real.pi_pos]
  hτ_eq := fun i _ hi2 => by simp [hi2]
  U := fun i => if i.val + 1 < L4 then v10Upper C r (i.val + 1) else (v10Upper C r (i.val + 1)).erase u5
  hU_sub := fun i => by simp only [Nat.zero_add]; split_ifs; exact Finset.Subset.rfl; exact Finset.erase_subset _ _
  hU_sector := fun i w hw => by
    simp only [Nat.zero_add]
    split_ifs at hw with hlt
    · rw [v10Upper_succ] at hw
      obtain ⟨α, hr, h0, hpi, hlo, hhi⟩ := apexUpper_sector (hclean i.val i.isLt) (hclean (i.val + 1) hlt) w hw
      exact ⟨α, hr, h0.le, hpi.le, by simp only [hlt, ite_true]; exact hlo, by simp only [i.isLt, ite_true]; exact hhi⟩
    · have hi : i.val + 1 = L4 := by omega
      have hu5 : u5 ∈ unitNbs M.X (ivP C r (L4 + 1)) := by rw [d.hnbs]; simp
      rw [v10Upper_succ] at hw
      obtain ⟨α, hr, h0, hpi, hlo, hhi⟩ := lawAL_sector (m := i.val) (u5 := u5) (hclean i.val i.isLt)
        (by simpa only [show i.val + 2 = L4 + 1 by omega] using hu5)
        (by simpa only [show i.val + 1 = L4 by omega] using d.hne.1)
        (by simpa only [show i.val + 3 = L4 + 2 by omega] using d.hne.2.2.1)
        (by simpa only [show i.val + 1 = L4 by omega] using d.hne.2.2.2.1) w hw
      exact ⟨α, hr, h0, hpi, by simp only [hlt, ite_false, show i.val + 2 = L4 + 1 by omega] at hlo ⊢; exact hlo,
        by simp only [i.isLt, ite_true]; exact hhi⟩
  hmerge_L := fun i hi hm => by
    simp only [Nat.zero_add, hi, ite_true] at hm ⊢
    exact (local_merged_geom hT (by omega) (by have := d.hlen; omega) (hclean i.val i.isLt).2.1
      (hclean (i.val + 1) hi).2.1 (hclean (i.val + 1) hi) hm).1
  hmerge_R := fun i hi hm => by
    simp only [Nat.zero_add] at hm ⊢
    have hmem := (local_merged_geom hT (by omega) (by have := d.hlen; omega) (hclean i.val i.isLt).2.1
      (hclean (i.val + 1) hi).2.1 (hclean (i.val + 1) hi) hm).2.1
    split_ifs with hlt
    · exact hmem
    · refine Finset.mem_erase.mpr ⟨?_, hmem⟩
      have hi1 : i.val + 1 = L4 - 1 := by omega
      have hsep := OuterV10CornerCompose.m5_last_merged_sep hT d hL4
        (by simpa [← hi1] using hclean (i.val + 1) hi) (by simpa [← hi1] using hm)
      intro he; rw [← hi1, ← he, dist_self] at hsep; linarith
  hdeg6_L := fun i hi hm h6 => by
    simp only [Nat.zero_add, hi, ite_true] at hm h6 ⊢
    exact ((local_merged_geom hT (by omega) (by have := d.hlen; omega) (hclean i.val i.isLt).2.1
      (hclean (i.val + 1) hi).2.1 (hclean (i.val + 1) hi) hm).2.2 h6).1
  hdeg6_R := fun i hi hm h6 => by
    simp only [Nat.zero_add] at hm h6 ⊢
    obtain ⟨v, hv, hvn, hvne⟩ := ((local_merged_geom hT (by omega) (by have := d.hlen; omega)
      (hclean i.val i.isLt).2.1 (hclean (i.val + 1) hi).2.1 (hclean (i.val + 1) hi) hm).2.2 h6).2
    refine ⟨v, ?_, hvn, hvne⟩
    split_ifs with hlt
    · exact hv
    · refine Finset.mem_erase.mpr ⟨?_, hv⟩
      have hi1 : i.val + 1 = L4 - 1 := by omega
      have hsep := OuterV10CornerCompose.m5_last_merged_sep hT d hL4
        (by simpa [← hi1] using hclean (i.val + 1) hi) (by simpa [← hi1] using hm)
      intro he; have hd := (Finset.mem_filter.mp hvn).2
      rw [he, dist_comm, hi1] at hd; linarith

/-- 3. Right sub-strip `[L4 .. L4 + R4]` after an interior degree-5 corner (`m5i`, `m = L4`). -/
noncomputable def SubStripCtx.ofMid5Right (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {L4 R4 : ℕ} {u5 : Plane} (hR4 : 1 ≤ R4) (hD : intLen C r = L4 + R4 + 2)
    (d : OuterV10CornerCompose.M5CornerData C r L4 u5)
    (hclean : ∀ j, 1 ≤ j → j ≤ R4 → CleanAt C r (L4 + j)) : SubStripCtx C r L4 R4 where
  hT := hT
  hM := by omega
  htri := fun i hi => by
    by_cases h0 : i = 0
    · subst h0; simpa using d.htriR
    · exact (hclean i (by omega) (by omega)).2.1
  hclean := fun i hi1 hi2 => hclean i hi1 (by omega)
  τ := fun i => if i.val = 0 then mid5GapR C r (L4 + 1) u5 else intConc C r (L4 + i.val)
  hτ_nn := fun i => by split_ifs with h; exact (m5_corner_gaps d).2.1; exact cleanAt_conc_nonneg (hclean i.val (by omega) (by omega))
  hτ_le := fun i => by
    split_ifs with h
    · simp only [h, Nat.add_zero]; have hg := m5_corner_gaps d; linarith [hg.1, hg.2.2, Real.pi_pos]
    · exact le_rfl
  hτ_eq := fun i hi1 _ => by simp [show i.val ≠ 0 by omega]
  U := fun i => if i.val = 0 then (v10Upper C r (L4 + 1)).erase u5 else v10Upper C r (L4 + i.val + 1)
  hU_sub := fun i => by split_ifs with h; rw [h, Nat.add_zero]; exact Finset.erase_subset _ _; exact Finset.Subset.rfl
  hU_sector := fun i w hw => by
    cases i with
    | mk iv hiv =>
      dsimp only at hw ⊢
      split_ifs at hw with h0
      · subst h0; simp only [Nat.add_zero]
        have hu5 : u5 ∈ unitNbs M.X (ivP C r (L4 + 1)) := by rw [d.hnbs]; simp
        rw [v10Upper_succ] at hw
        obtain ⟨α, hr, h0', hpi, hlo, hhi⟩ := lawAR_sector (m := L4) (u5 := u5)
          (hclean 1 (by omega) (by omega)) hu5 d.hne.1 d.hne.2.2.1 d.hne.2.2.2.2 w hw
        exact ⟨α, hr, h0', hpi, by simpa using hlo, by simpa using hhi⟩
      · rw [v10Upper_succ] at hw
        obtain ⟨α, hr, h0', hpi, hlo, hhi⟩ := apexUpper_sector (hclean iv (by omega) (by omega))
          (by simpa only [Nat.add_assoc] using hclean (iv + 1) (by omega) (by omega)) w hw
        exact ⟨α, hr, h0'.le, hpi.le,
          by simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]; simpa only [Nat.add_assoc] using hlo,
          by simp only [h0, ite_false]; exact hhi⟩
  hmerge_L := fun i hi hm => by
    have htriL : isTriEdge M.X C (intVert C r (L4 + i.val + 1)) := by
      by_cases h0 : i.val = 0
      · rw [h0, Nat.add_zero]; exact d.htriR
      · exact (hclean i.val (by omega) (by omega)).2.1
    have hmem := (local_merged_geom hT (by omega) (by omega) htriL
      (by simpa only [Nat.add_assoc] using (hclean (i.val + 1) (by omega) (by omega)).2.1)
      (hclean (i.val + 1) (by omega) (by omega)) hm).1
    split_ifs with h0
    · rw [h0, Nat.add_zero] at hmem hm ⊢
      refine Finset.mem_erase.mpr ⟨?_, hmem⟩
      have hang := (cleanAt_conc_le_600_of_merged (hclean 1 (by omega) (by omega)) hm.1 hm.2).2
      rw [← pi_div_three_eq_ddeg, intConc_eq_walkAngle_sub] at hang
      have hsep := OuterV10CornerCompose.m5_merged_right_sep hT d le_rfl (by omega) d.htriR hang
      intro he; rw [← he, dist_self] at hsep; linarith
    · exact hmem
  hmerge_R := fun i hi hm => by
    have htriL : isTriEdge M.X C (intVert C r (L4 + i.val + 1)) := by
      by_cases h0 : i.val = 0
      · rw [h0, Nat.add_zero]; exact d.htriR
      · exact (hclean i.val (by omega) (by omega)).2.1
    simp only [show i.val + 1 ≠ 0 by omega, ite_false]
    simpa only [Nat.add_assoc] using (local_merged_geom hT (by omega) (by omega) htriL
      (by simpa only [Nat.add_assoc] using (hclean (i.val + 1) (by omega) (by omega)).2.1)
      (hclean (i.val + 1) (by omega) (by omega)) hm).2.1
  hdeg6_L := fun i hi hm h6 => by
    have htriL : isTriEdge M.X C (intVert C r (L4 + i.val + 1)) := by
      by_cases h0 : i.val = 0
      · rw [h0, Nat.add_zero]; exact d.htriR
      · exact (hclean i.val (by omega) (by omega)).2.1
    obtain ⟨u, hu, hun, hune⟩ := ((local_merged_geom hT (by omega) (by omega) htriL
      (by simpa only [Nat.add_assoc] using (hclean (i.val + 1) (by omega) (by omega)).2.1)
      (hclean (i.val + 1) (by omega) (by omega)) hm).2.2 h6).1
    refine ⟨u, ?_, hun, hune⟩
    split_ifs with h0
    · rw [h0, Nat.add_zero] at hu hm hun
      refine Finset.mem_erase.mpr ⟨?_, hu⟩
      have hang := (cleanAt_conc_le_600_of_merged (hclean 1 (by omega) (by omega)) hm.1 hm.2).2
      rw [← pi_div_three_eq_ddeg, intConc_eq_walkAngle_sub] at hang
      have hsep := OuterV10CornerCompose.m5_merged_right_sep hT d le_rfl (by omega) d.htriR hang
      intro he; have hd := (Finset.mem_filter.mp hun).2; rw [he, dist_comm] at hd; linarith
    · exact hu
  hdeg6_R := fun i hi hm h6 => by
    have htriL : isTriEdge M.X C (intVert C r (L4 + i.val + 1)) := by
      by_cases h0 : i.val = 0
      · rw [h0, Nat.add_zero]; exact d.htriR
      · exact (hclean i.val (by omega) (by omega)).2.1
    simp only [show i.val + 1 ≠ 0 by omega, ite_false]
    simpa only [Nat.add_assoc] using ((local_merged_geom hT (by omega) (by omega) htriL
      (by simpa only [Nat.add_assoc] using (hclean (i.val + 1) (by omega) (by omega)).2.1)
      (hclean (i.val + 1) (by omega) (by omega)) hm).2.2 h6).2

/-- 4. Left sub-strip `[0 .. L4]` before an interior non-triangular edge (`mnti`, `m = L4`). -/
noncomputable def SubStripCtx.ofMntiLeft (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {L4 : ℕ} {wA wB : Plane} (hL4 : 1 ≤ L4) (d : MntiCornerData C r L4 wA wB)
    (hclean : ∀ j, j < L4 → CleanAt C r j) : SubStripCtx C r 0 L4 where
  hT := hT
  hM := by have := d.hlen; omega
  htri := fun i hi => by simpa using (hclean i hi).2.1
  hclean := fun i _ hi2 => by simpa using hclean i hi2
  τ := fun i => if i.val < L4 then intConc C r i.val else mid5GapL C r (L4 + 1) wA
  hτ_nn := fun i => by
    split_ifs with h
    · exact cleanAt_conc_nonneg (hclean i.val h)
    · rw [mid5GapL_succ]; linarith [(OuterV10Corners.mnti_data_sectorA d).2.2.2]
  hτ_le := fun i => by
    simp only [Nat.zero_add]
    split_ifs with h
    · exact le_rfl
    · have hi : i.val = L4 := by omega
      rw [hi, mid5GapL_succ, intConc_eq_walkAngle_sub]
      linarith [(OuterV10Corners.mnti_data_sectorA d).2.1]
  hτ_eq := fun i _ hi2 => by simp [hi2]
  U := fun i => if i.val + 1 < L4 then v10Upper C r (i.val + 1) else (v10Upper C r (i.val + 1)).erase wA
  hU_sub := fun i => by simp only [Nat.zero_add]; split_ifs; exact Finset.Subset.rfl; exact Finset.erase_subset _ _
  hU_sector := fun i w hw => by
    simp only [Nat.zero_add]
    split_ifs at hw with hlt
    · rw [v10Upper_succ] at hw
      obtain ⟨α, hr, h0, hpi, hlo, hhi⟩ := apexUpper_sector (hclean i.val i.isLt) (hclean (i.val + 1) hlt) w hw
      exact ⟨α, hr, h0.le, hpi.le, by simp only [hlt, ite_true]; exact hlo, by simp only [i.isLt, ite_true]; exact hhi⟩
    · have hi : i.val + 1 = L4 := by omega
      rw [v10Upper_succ] at hw
      obtain ⟨α, hr, h0, hpi, hlo, hhi⟩ := lawAL_sector (m := i.val) (u5 := wA) (hclean i.val i.isLt)
        (by simpa only [show i.val + 2 = L4 + 1 by omega] using d.hA)
        (by simpa only [show i.val + 1 = L4 by omega] using d.hneA.1)
        (by simpa only [show i.val + 3 = L4 + 2 by omega] using d.hneA.2.2)
        (by simpa only [show i.val + 1 = L4 by omega] using d.hneA.2.1) w hw
      exact ⟨α, hr, h0, hpi, by simp only [hlt, ite_false, show i.val + 2 = L4 + 1 by omega] at hlo ⊢; exact hlo,
        by simp only [i.isLt, ite_true]; exact hhi⟩
  hmerge_L := fun i hi hm => by
    simp only [Nat.zero_add, hi, ite_true] at hm ⊢
    exact (local_merged_geom hT (by omega) (by have := d.hlen; omega) (hclean i.val i.isLt).2.1
      (hclean (i.val + 1) hi).2.1 (hclean (i.val + 1) hi) hm).1
  hmerge_R := fun i hi hm => by
    simp only [Nat.zero_add] at hm ⊢
    have hmem := (local_merged_geom hT (by omega) (by have := d.hlen; omega) (hclean i.val i.isLt).2.1
      (hclean (i.val + 1) hi).2.1 (hclean (i.val + 1) hi) hm).2.1
    split_ifs with hlt
    · exact hmem
    · refine Finset.mem_erase.mpr ⟨?_, hmem⟩
      have hi1 : i.val + 1 = L4 - 1 := by omega
      have hsep := (OuterV10CornerCompose.mnti_last_merged_sep hT d hL4 (by simpa [← hi1] using hclean (i.val + 1) hi)
        (by simpa [← hi1] using hm)).1
      intro he; rw [← hi1, ← he, dist_self] at hsep; linarith
  hdeg6_L := fun i hi hm h6 => by
    simp only [Nat.zero_add, hi, ite_true] at hm h6 ⊢
    exact ((local_merged_geom hT (by omega) (by have := d.hlen; omega) (hclean i.val i.isLt).2.1
      (hclean (i.val + 1) hi).2.1 (hclean (i.val + 1) hi) hm).2.2 h6).1
  hdeg6_R := fun i hi hm h6 => by
    simp only [Nat.zero_add] at hm h6 ⊢
    obtain ⟨v, hv, hvn, hvne⟩ := ((local_merged_geom hT (by omega) (by have := d.hlen; omega)
      (hclean i.val i.isLt).2.1 (hclean (i.val + 1) hi).2.1 (hclean (i.val + 1) hi) hm).2.2 h6).2
    refine ⟨v, ?_, hvn, hvne⟩
    split_ifs with hlt
    · exact hv
    · refine Finset.mem_erase.mpr ⟨?_, hv⟩
      have hi1 : i.val + 1 = L4 - 1 := by omega
      have hsep := (OuterV10CornerCompose.mnti_last_merged_sep hT d hL4 (by simpa [← hi1] using hclean (i.val + 1) hi)
        (by simpa [← hi1] using hm)).1
      intro he; have hd := (Finset.mem_filter.mp hvn).2; rw [he, dist_comm, hi1] at hd; linarith

/-- 5. Right sub-strip `[L4 + 1 .. L4 + 1 + R4]` after an interior non-triangular edge (`mnti`). -/
noncomputable def SubStripCtx.ofMntiRight (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {L4 R4 : ℕ} {wA wB : Plane} (hR4 : 1 ≤ R4) (hD : intLen C r = L4 + R4 + 3)
    (d : MntiCornerData C r L4 wA wB)
    (hclean : ∀ j, 1 ≤ j → j ≤ R4 → CleanAt C r (L4 + 1 + j)) : SubStripCtx C r (L4 + 1) R4 where
  hT := hT
  hM := by omega
  htri := fun i hi => by
    by_cases h0 : i = 0
    · subst h0; simpa using d.htriB
    · exact (hclean i (by omega) (by omega)).2.1
  hclean := fun i hi1 hi2 => hclean i hi1 (by omega)
  τ := fun i => if i.val = 0 then mid5GapR C r (L4 + 2) wB else intConc C r (L4 + 1 + i.val)
  hτ_nn := fun i => by
    split_ifs with h
    · rw [mid5GapR_succ]; linarith [(OuterV10Corners.mnti_data_sectorB d).2.1]
    · exact cleanAt_conc_nonneg (hclean i.val (by omega) (by omega))
  hτ_le := fun i => by
    split_ifs with h
    · simp only [h, Nat.add_zero, mid5GapR_succ, intConc_eq_walkAngle_sub]
      linarith [(OuterV10Corners.mnti_data_sectorB d).2.2.1]
    · exact le_rfl
  hτ_eq := fun i hi1 _ => by simp [show i.val ≠ 0 by omega]
  U := fun i => if i.val = 0 then (v10Upper C r (L4 + 2)).erase wB else v10Upper C r (L4 + 1 + i.val + 1)
  hU_sub := fun i => by split_ifs with h; rw [h, Nat.add_zero]; exact Finset.erase_subset _ _; exact Finset.Subset.rfl
  hU_sector := fun i w hw => by
    cases i with
    | mk iv hiv =>
      dsimp only at hw ⊢
      split_ifs at hw with h0
      · subst h0; simp only [Nat.add_zero]
        rw [v10Upper_succ] at hw
        obtain ⟨α, hr, h0', hpi, hlo, hhi⟩ := lawAR_sector (m := L4 + 1) (u5 := wB)
          (hclean 1 (by omega) (by omega)) d.hB d.hneB.2.2 d.hneB.1 d.hneB.2.1 w hw
        exact ⟨α, hr, h0', hpi, by simpa using hlo, by simpa using hhi⟩
      · rw [v10Upper_succ] at hw
        obtain ⟨α, hr, h0', hpi, hlo, hhi⟩ := apexUpper_sector (hclean iv (by omega) (by omega))
          (by simpa only [Nat.add_assoc] using hclean (iv + 1) (by omega) (by omega)) w hw
        exact ⟨α, hr, h0'.le, hpi.le,
          by simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]; simpa only [Nat.add_assoc] using hlo,
          by simp only [h0, ite_false]; exact hhi⟩
  hmerge_L := fun i hi hm => by
    have htriL : isTriEdge M.X C (intVert C r (L4 + 1 + i.val + 1)) := by
      by_cases h0 : i.val = 0
      · rw [h0, Nat.add_zero]; exact d.htriB
      · exact (hclean i.val (by omega) (by omega)).2.1
    have hmem := (local_merged_geom hT (by omega) (by omega) htriL
      (by simpa only [Nat.add_assoc] using (hclean (i.val + 1) (by omega) (by omega)).2.1)
      (hclean (i.val + 1) (by omega) (by omega)) hm).1
    split_ifs with h0
    · rw [h0, Nat.add_zero] at hmem hm ⊢
      refine Finset.mem_erase.mpr ⟨?_, hmem⟩
      have hsep := mnti_merged_right_sep d (hclean 1 (by omega) (by omega)) hm
      intro he; rw [← he, dist_self] at hsep; linarith
    · exact hmem
  hmerge_R := fun i hi hm => by
    have htriL : isTriEdge M.X C (intVert C r (L4 + 1 + i.val + 1)) := by
      by_cases h0 : i.val = 0
      · rw [h0, Nat.add_zero]; exact d.htriB
      · exact (hclean i.val (by omega) (by omega)).2.1
    simp only [show i.val + 1 ≠ 0 by omega, ite_false]
    simpa only [Nat.add_assoc] using (local_merged_geom hT (by omega) (by omega) htriL
      (by simpa only [Nat.add_assoc] using (hclean (i.val + 1) (by omega) (by omega)).2.1)
      (hclean (i.val + 1) (by omega) (by omega)) hm).2.1
  hdeg6_L := fun i hi hm h6 => by
    have htriL : isTriEdge M.X C (intVert C r (L4 + 1 + i.val + 1)) := by
      by_cases h0 : i.val = 0
      · rw [h0, Nat.add_zero]; exact d.htriB
      · exact (hclean i.val (by omega) (by omega)).2.1
    obtain ⟨u, hu, hun, hune⟩ := ((local_merged_geom hT (by omega) (by omega) htriL
      (by simpa only [Nat.add_assoc] using (hclean (i.val + 1) (by omega) (by omega)).2.1)
      (hclean (i.val + 1) (by omega) (by omega)) hm).2.2 h6).1
    refine ⟨u, ?_, hun, hune⟩
    split_ifs with h0
    · rw [h0, Nat.add_zero] at hu hm hun
      refine Finset.mem_erase.mpr ⟨?_, hu⟩
      have hsep := mnti_merged_right_sep d (hclean 1 (by omega) (by omega)) hm
      intro he; have hd := (Finset.mem_filter.mp hun).2; rw [he, dist_comm] at hd; linarith
    · exact hu
  hdeg6_R := fun i hi hm h6 => by
    have htriL : isTriEdge M.X C (intVert C r (L4 + 1 + i.val + 1)) := by
      by_cases h0 : i.val = 0
      · rw [h0, Nat.add_zero]; exact d.htriB
      · exact (hclean i.val (by omega) (by omega)).2.1
    simp only [show i.val + 1 ≠ 0 by omega, ite_false]
    simpa only [Nat.add_assoc] using ((local_merged_geom hT (by omega) (by omega) htriL
      (by simpa only [Nat.add_assoc] using (hclean (i.val + 1) (by omega) (by omega)).2.1)
      (hclean (i.val + 1) (by omega) (by omega)) hm).2.2 h6).2

/-! ## Section E: Bridges, `SingleIntervalRefuted`, `NodeSemanticsV10`, and Non-M1 Family Classifiers -/

/-! ### SubStripCtx credit, age, and corner concavity bridges -/

theorem SubStripCtx.SubIsPipe2Step.half_conc {off sz : ℕ} {ctx : SubStripCtx C r off sz}
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {k : ℕ} (hp : ctx.SubIsPipe2Step k) :
    Real.pi / 6 ≤ ctx.τ ⟨k, by have := hp.1; omega⟩ / 2 +
        ctx.τ ⟨k + 1, by have := hp.1; omega⟩ + ctx.τ ⟨k + 2, by have := hp.1; omega⟩ / 2 ∧
      (300 : ℝ) * ddeg ≤ ctx.τ ⟨k, by have := hp.1; omega⟩ +
        ctx.τ ⟨k + 1, by have := hp.1; omega⟩ + ctx.τ ⟨k + 2, by have := hp.1; omega⟩ := by
  have h2 := (ctx.sub_freePair_conc (i := ⟨k, by have := hp.1; omega⟩) hp.1
    ((ctx.sub_colState_st2_iff hsmall (by have := hp.1; omega)).mp hp.2.1).ge
    ((ctx.sub_colState_st2_iff hsmall hp.1).mp hp.2.2.1).ge hp.2.2.2).2
  have h0 := ctx.hτ_nn ⟨k, by have := hp.1; omega⟩
  have h3 := ctx.hτ_nn ⟨k + 2, by have := hp.1; omega⟩
  rw [← pi_div_six_eq_ddeg] at h2
  exact ⟨h2, by rw [← pi_div_six_eq_ddeg]; linarith⟩

/-- In any `SubStripCtx` with `subConc < 600 * ddeg`, once `total = 1` is reached, every subsequent
step keeps `total = 1` and advances `age` deterministically by `ageStep = min 3 (age + 1)`. -/
theorem SubStripCtx.subRawState_age_step_of_one {off sz : ℕ} {ctx : SubStripCtx C r off sz}
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {m : ℕ} (hm : m + 1 < sz)
    (ht : (ctx.subRawState m).total = 1) :
    (ctx.subRawState (m + 1)).age = min 3 ((ctx.subRawState m).age + 1) := by
  have ht1 : (ctx.subRawState (m + 1)).total = 1 := by
    have hle := ctx.sub_raw_total_le_one hsmall hm
    have hmo := ctx.subRawState_total_mono hsmall (n₁ := m) (n₂ := m + 1) (by omega) hm
    omega
  have h60 : (ctx.subRawState m).has60 = false := ctx.subRawState_has60_false hsmall (by omega)
  have hne3 : ctx.subColState (m + 1) ≠ .st3 := ctx.sub_colState_ne_st3 hsmall (m + 1)
  have hbr := ctx.subRawBranch_spec hsmall hm
  set s := ctx.subRawState m
  set c := ctx.subColState (m + 1)
  set b := ctx.subRawBranch m
  have htot0 : s.total = 1 := ht
  have h60' : s.has60 = false := h60
  have hne3' : c ≠ .st3 := hne3
  have hb : b ∈ frozenBranches s (m + 2) c := hbr.1
  have hset0 : b.set60 = false := hbr.2.2
  unfold frozenBranches at hb; dsimp only at hb
  change b.age = min 3 (s.age + 1)
  by_cases hc0 : c = .st0
  · simp only [hc0, ite_true, List.mem_singleton] at hb
    rw [hb]; simp [frozenEntry, frozenMulti, FrozenState.ageStep, htot0]
  · have hadd0 : b.addTele = 0 := by
      have h1 : (frozenAdvance s (m + 2) c b).total = 1 := ht1
      simp only [frozenAdvance, hc0, ite_false, FrozenState.total, runDefect, h60', hset0,
        Bool.or_self, Bool.false_eq_true] at h1
      have h0 : s.rClosed + max s.rTele 0 = 1 := by
        simpa only [FrozenState.total, runDefect, h60', Bool.false_eq_true, ite_false] using htot0
      omega
    have heage_of : (frozenEntry s (m + 2) c).add = 0 → (frozenEntry s (m + 2) c).age = s.ageStep := by
      intro he0; unfold frozenEntry at he0 ⊢; split_ifs at he0 ⊢; simp_all
    have hage_entry : b.age = (frozenEntry s (m + 2) c).age ∧
        (frozenEntry s (m + 2) c).add = 0 := by
      simp only [hc0, hne3', ite_false] at hb
      split_ifs at hb <;> simp_all
      all_goals aesop
    rw [hage_entry.1, heage_of hage_entry.2]; simp [FrozenState.ageStep, htot0]

theorem SubStripCtx.subRawState_age_from_zero {off sz : ℕ} {ctx : SubStripCtx C r off sz}
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg) {a n : ℕ}
    (han : a ≤ n) (hn : n < sz) (ht : (ctx.subRawState a).total = 1)
    (ha0 : (ctx.subRawState a).age = 0) :
    (ctx.subRawState n).age = min 3 ((n - a : ℕ) : ℤ) := by
  induction han with
  | refl => simp [ha0]
  | @step m hle ih =>
    have hm : a ≤ m := hle
    have htm : (ctx.subRawState m).total = 1 := by
      have h1 := ctx.subRawState_total_mono hsmall hm (by omega)
      have h2 := ctx.sub_raw_total_le_one hsmall (by omega : m < sz)
      omega
    have hst := ctx.subRawState_age_step_of_one hsmall hn htm
    rw [hst, ih (by omega)]
    have : ((m + 1 - a : ℕ) : ℤ) = ((m - a : ℕ) : ℤ) + 1 := by omega
    rw [this]; omega

/-- Mapping localized `SubStripCtx` credit to an interval `IntCreditV9`. -/
theorem subStrip_intCredit {off sz : ℕ} {ctx : SubStripCtx C r off sz}
    (hclean : ∀ j, j ≤ sz → CleanAt C r (off + j))
    (hτ : ∀ j : Fin (sz + 1), ctx.τ j = intConc C r (off + j.val))
    (hsz : 1 ≤ sz) (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    (htot : (ctx.subRawState (sz - 1)).total = 1) :
    let s := ctx.subRawState (sz - 1)
    let lo := if s.leftFree sz then off + 2 else off
    let hi := if s.rightFree sz then off + sz - 1 else off + sz + 1
    IntCreditV9 C r lo (hi - lo) (300 * ddeg) := by
  classical
  dsimp only
  have hM := ctx.hM
  set s := ctx.subRawState (sz - 1)
  obtain ⟨S, hc, hs⟩ := ctx.sub_raw_credit hsmall hsz htot
  let f : Fin (sz + 1) → Fin (intLen C r - 1) := fun j => ⟨off + j.val, by omega⟩
  have hfinj : Function.Injective f := fun a b hab =>
    Fin.ext (by have := congrArg Fin.val hab; dsimp only [f] at this; omega)
  refine ⟨S.image f, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hx
    apply mem_win.mpr
    have hlo : (if s.leftFree sz then off + 2 else off) ≤ off + j.val := by
      split_ifs with hlf; have := (hs j hjS).1 hlf; omega; omega
    have hhi : off + j.val < (if s.rightFree sz then off + sz - 1 else off + sz + 1) := by
      split_ifs with hrf; have := (hs j hjS).2 hrf; omega; omega
    exact ⟨hlo, by dsimp only [f]; omega⟩
  · refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact (deg4TriTri_iff_cleanAt _).mpr (hclean j.val (by omega))
    · rw [Finset.sum_image (fun a _ b _ hab => hfinj hab)]
      exact le_trans hc (le_of_eq (Finset.sum_congr rfl fun j _ => hτ j))

/-- An unmerged `(2, 2)` step in a clean `SubStripCtx` is a true interval `FreePairAt`. -/
theorem subStrip_freePairAt {off sz : ℕ} {ctx : SubStripCtx C r off sz}
    (hclean : ∀ j, j ≤ sz → CleanAt C r (off + j))
    (hU : ∀ i : Fin sz, ctx.U i = v10Upper C r (off + i.val + 1))
    (hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg)
    {k : ℕ} (hp : ctx.SubIsPipe2Step k) :
    FreePairAt C r (off + k) := by
  have hk := hp.1
  have h2L : 2 ≤ (apexUpper C r (off + k)).card := by
    have h1 := (ctx.sub_colState_st2_iff hsmall (by omega : k < sz)).mp hp.2.1
    rw [hU ⟨k, by omega⟩] at h1; dsimp only at h1; rw [v10Upper_succ] at h1; omega
  have h2R : 2 ≤ (apexUpper C r (off + k + 1)).card := by
    have h1 := (ctx.sub_colState_st2_iff hsmall hk).mp hp.2.2.1
    rw [hU ⟨k + 1, hk⟩] at h1; dsimp only at h1
    rw [show off + (k + 1) + 1 = (off + k + 1) + 1 by omega, v10Upper_succ] at h1; omega
  have hdj : Disjoint (apexUpper C r (off + k)) (apexUpper C r (off + k + 1)) := by
    have h1 := ctx.sub_not_merged_disjoint (i := ⟨k, by omega⟩) hk hp.2.2.2
    rw [hU ⟨k, by omega⟩, hU ⟨k + 1, hk⟩] at h1; dsimp only at h1
    rw [v10Upper_succ, show off + (k + 1) + 1 = (off + k + 1) + 1 by omega, v10Upper_succ] at h1
    exact h1
  exact ⟨hclean k (by omega), by simpa only [Nat.add_assoc] using hclean (k + 1) (by omega),
    by simpa only [Nat.add_assoc] using hclean (k + 2) (by omega), h2L, h2R, hdj⟩

/-- Exact concavity partition for an `m5i` interval: `ctxL.subConc + 600*ddeg + ctxR.subConc = intTEff`. -/
theorem m5i_subConc_sum_eq (hT : intTEff C r ≤ 5 * Real.pi / 6) {L4 R4 : ℕ} {u5 : Plane}
    (hL4 : 1 ≤ L4) (hR4 : 1 ≤ R4) (hD : intLen C r = L4 + R4 + 2)
    (htriF : isTriEdge M.X C (deg3Idx C r))
    (htriLast : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))))
    (d : OuterV10CornerCompose.M5CornerData C r L4 u5)
    (hcleanL : ∀ j, j < L4 → CleanAt C r j)
    (hcleanR : ∀ j, 1 ≤ j → j ≤ R4 → CleanAt C r (L4 + j)) :
    (SubStripCtx.ofMid5Left hT hL4 d hcleanL).subConc 0 (L4 + 1) +
      (SubStripCtx.ofMid5Right hT hR4 hD d hcleanR).subConc 0 (R4 + 1) +
      (600 : ℝ) * ddeg = intTEff C r := by
  have hturn : intervalTurn C r = Real.pi / 3 - ∑ j : Fin (intLen C r - 1), intConc C r j.val :=
    intervalTurn_both_tri_eq C r htriF htriLast
  have hte : intTEff C r = ∑ j : Fin (intLen C r - 1), intConc C r j.val := by
    unfold intTEff; linarith
  have hL : (SubStripCtx.ofMid5Left hT hL4 d hcleanL).subConc 0 (L4 + 1) =
      (∑ i ∈ Finset.range L4, intConc C r i) + mid5GapL C r (L4 + 1) u5 := by
    unfold SubStripCtx.subConc
    simp only [SubStripCtx.ofMid5Left, Nat.zero_add, Nat.zero_le, true_and, Fin.isLt, ite_true]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.isLt, ite_true, Fin.val_last, lt_self_iff_false, ite_false]
    rw [Fin.sum_univ_eq_sum_range (fun i => intConc C r i)]
  have hR : (SubStripCtx.ofMid5Right hT hR4 hD d hcleanR).subConc 0 (R4 + 1) =
      mid5GapR C r (L4 + 1) u5 + ∑ i ∈ Finset.range R4, intConc C r (L4 + 1 + i) := by
    unfold SubStripCtx.subConc
    simp only [SubStripCtx.ofMid5Right, Nat.zero_add, Nat.zero_le, true_and, Fin.isLt, ite_true]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ite_true, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ite_false]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => intConc C r (L4 + (i + 1)))]
    refine Finset.sum_congr rfl fun i _ => by ring_nf
  have htot : ∑ j : Fin (intLen C r - 1), intConc C r j.val =
      (∑ i ∈ Finset.range L4, intConc C r i) + intConc C r L4 +
        ∑ i ∈ Finset.range R4, intConc C r (L4 + 1 + i) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => intConc C r i),
      show intLen C r - 1 = (L4 + 1) + R4 by omega, Finset.sum_range_add, Finset.sum_range_succ]
  have hgap := (m5_corner_gaps d).2.2
  rw [hte, htot, hL, hR, ← pi_div_three_eq_ddeg]; linarith

/-- Concavity lower bound for an `mnti` interval: left + right sub-strips + `600*ddeg ≤ intTEff`. -/
theorem mnti_subConc_sum_le (hT : intTEff C r ≤ 5 * Real.pi / 6) {L4 R4 : ℕ} {wA wB : Plane}
    (hD : intLen C r = L4 + R4 + 3)
    (htriF : isTriEdge M.X C (deg3Idx C r))
    (htriLast : isTriEdge M.X C (C.poly.prev (deg3Idx C (cycNext (numIntervals_pos C) r))))
    (d : MntiCornerData C r L4 wA wB)
    (hcleanL : ∀ j, j < L4 → CleanAt C r j)
    (hcleanR : ∀ j, 1 ≤ j → j ≤ R4 → CleanAt C r (L4 + 1 + j)) :
    (if hL : 1 ≤ L4 then (SubStripCtx.ofMntiLeft hT hL d hcleanL).subConc 0 (L4 + 1) else 0) +
      (if hR : 1 ≤ R4 then (SubStripCtx.ofMntiRight hT hR hD d hcleanR).subConc 0 (R4 + 1) else 0) +
      (600 : ℝ) * ddeg ≤ intTEff C r := by
  have hturn : intervalTurn C r = Real.pi / 3 - ∑ j : Fin (intLen C r - 1), intConc C r j.val :=
    intervalTurn_both_tri_eq C r htriF htriLast
  have hte : intTEff C r = ∑ j : Fin (intLen C r - 1), intConc C r j.val := by
    unfold intTEff; linarith
  have htot : ∑ j : Fin (intLen C r - 1), intConc C r j.val =
      (∑ i ∈ Finset.range L4, intConc C r i) + (intConc C r L4 + intConc C r (L4 + 1)) +
        ∑ i ∈ Finset.range R4, intConc C r (L4 + 2 + i) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => intConc C r i),
      show intLen C r - 1 = (L4 + 2) + R4 by omega, Finset.sum_range_add,
      Finset.sum_range_succ, Finset.sum_range_succ]; ring
  have hLle : (if hL : 1 ≤ L4 then (SubStripCtx.ofMntiLeft hT hL d hcleanL).subConc 0 (L4 + 1) else 0) ≤
      (∑ i ∈ Finset.range L4, intConc C r i) + mid5GapL C r (L4 + 1) wA := by
    split_ifs with hL
    · unfold SubStripCtx.subConc
      simp only [SubStripCtx.ofMntiLeft, Nat.zero_add, Nat.zero_le, true_and, Fin.isLt, ite_true]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.isLt, ite_true, Fin.val_last, lt_self_iff_false, ite_false]
      rw [Fin.sum_univ_eq_sum_range (fun i => intConc C r i)]
    · have h0 : L4 = 0 := by omega
      subst h0; simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      rw [mid5GapL_succ]; linarith [(OuterV10Corners.mnti_data_sectorA d).2.2.2]
  have hRle : (if hR : 1 ≤ R4 then (SubStripCtx.ofMntiRight hT hR hD d hcleanR).subConc 0 (R4 + 1) else 0) ≤
      mid5GapR C r (L4 + 2) wB + ∑ i ∈ Finset.range R4, intConc C r (L4 + 2 + i) := by
    split_ifs with hR
    · unfold SubStripCtx.subConc
      simp only [SubStripCtx.ofMntiRight, Nat.zero_add, Nat.zero_le, true_and, Fin.isLt, ite_true]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ite_true, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ite_false]
      rw [Fin.sum_univ_eq_sum_range (fun i => intConc C r (L4 + 1 + (i + 1)))]
      have heq : ∑ i ∈ Finset.range R4, intConc C r (L4 + 1 + (i + 1)) =
          ∑ i ∈ Finset.range R4, intConc C r (L4 + 2 + i) :=
        Finset.sum_congr rfl fun i _ => by ring_nf
      rw [heq]
    · have h0 : R4 = 0 := by omega
      subst h0; simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      rw [mid5GapR_succ]; linarith [(OuterV10Corners.mnti_data_sectorB d).2.1]
  have hgap := mnti_gaps_le_conc d
  rw [hte, htot, ← pi_div_three_eq_ddeg]; linarith

/-- Right `1τ` certificate for `S3_hi_FF_R1tau` (`354`) on corner sub-strips (`m5i` and `mnti`),
uniformly covering BOTH `R4 ≥ 4` and the corner-gap case `R4 = 3` (`SubIsPipe2Step (R4 - 3)`). -/
theorem corner_s3_hi_r1tau_cert {off R4 : ℕ} {ctxR : SubStripCtx C r off R4}
    (hR4 : 3 ≤ R4) (hD : intLen C r = off + R4 + 2)
    (hsmall : ctxR.subConc 0 (R4 + 1) < 600 * ddeg)
    (hbound : ctxR.subConc 0 (R4 + 1) + (600 : ℝ) * ddeg ≤ intTEff C r)
    (ht3 : ctxR.τ ⟨R4, by omega⟩ = intConc C r (intLen C r - 2))
    (hp2 : ctxR.SubIsPipe2Step (R4 - 3))
    (hrFree : RFreeAt C r (intLen C r - 3)) :
    ∃ sR : ℝ, V9Cert C r (-300) .none (.oneTau 335) 0 sR ∅ (apexUpper C r (intLen C r - 3)) := by
  let k := R4 - 3
  let t0 := ctxR.τ ⟨k, by omega⟩
  let t1 := ctxR.τ ⟨k + 1, by omega⟩
  let t2 := ctxR.τ ⟨k + 2, by omega⟩
  let t3 := ctxR.τ ⟨k + 3, by omega⟩
  have h1 := hp2.half_conc hsmall
  have ht2_eq : t2 = intConc C r (intLen C r - 3) := by
    have := ctxR.hτ_eq ⟨k + 2, by omega⟩ (by dsimp [k]; omega) (by dsimp [k]; omega)
    simpa only [t2, show off + (k + 2) = intLen C r - 3 by omega] using this
  have ht3_eq : t3 = intConc C r (intLen C r - 2) := by
    have heq : (⟨k + 3, by omega⟩ : Fin (R4 + 1)) = ⟨R4, by omega⟩ := Fin.ext (by dsimp [k]; omega)
    exact (congrArg ctxR.τ heq).trans ht3
  let eR := t0 + t1 + t2 + t3
  have heR_le : eR ≤ ctxR.subConc 0 (R4 + 1) := by
    classical
    let j0 : Fin (R4 + 1) := ⟨k, by omega⟩
    let j1 : Fin (R4 + 1) := ⟨k + 1, by omega⟩
    let j2 : Fin (R4 + 1) := ⟨k + 2, by omega⟩
    let j3 : Fin (R4 + 1) := ⟨k + 3, by omega⟩
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : Fin (R4 + 1) => ctxR.τ j)
      (Finset.subset_univ {j0, j1, j2, j3}) (fun j _ _ => ctxR.hτ_nn j)
    rw [Finset.sum_insert (by simp [Fin.ext_iff, j0, j1, j2, j3]),
      Finset.sum_insert (by simp [Fin.ext_iff, j1, j2, j3]),
      Finset.sum_pair (by simp [Fin.ext_iff, j2, j3])] at hsub
    have huniv : ctxR.subConc 0 (R4 + 1) = ∑ j : Fin (R4 + 1), ctxR.τ j := by
      unfold SubStripCtx.subConc; apply Finset.sum_congr rfl; intro j _; simp [j.isLt]
    rw [huniv]; dsimp only [eR, t0, t1, t2, t3, j0, j1, j2, j3] at hsub ⊢; linarith
  have h0_nn : 0 ≤ t0 := ctxR.hτ_nn _
  have h3_nn : 0 ≤ t3 := ctxR.hτ_nn _
  have heR_ge : (300 : ℝ) * ddeg ≤ eR := by dsimp only [eR, t0, t1, t2]; linarith [h1.2]
  have hexpo_le : expo eR 335 ≤ eR - 300 * ddeg :=
    max_le (by linarith) (by have := ddeg_pos; push_cast; linarith)
  refine ⟨expo eR 335, ⟨le_rfl, expo_nonneg _ _, ?_⟩, trivial, ?_⟩
  · unfold intTEff at hbound; rw [pi_div_three_eq_ddeg] at hbound; push_cast; linarith
  · refine ⟨intLen C r - 3, intConc C r (intLen C r - 3), t0 + t1, rFreeAt_rExt hrFree, ?_, ?_⟩
    · rw [← ht2_eq]; dsimp only [t0, t1, t2]; linarith [h1.1]
    · rw [← ht2_eq, show intLen C r - 3 + 1 = intLen C r - 2 by omega, ← ht3_eq]
      have hle := le_expo eR 335; push_cast at hle ⊢; dsimp only [eR] at hle; linarith

/-- Exact `2!!` step predicate on a clean strip (`MergedAt (k+1)` with 3 external neighbors). -/
def IsTwoBangStep (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (k : ℕ) : Prop :=
  k + 4 ≤ intLen C r ∧ v10ColState C r (k + 1) = .st2 ∧ v10ColState C r (k + 2) = .st2 ∧
    MergedAt C r (k + 1) ∧ (mergedExternal C r (k + 1)).card = 3

/-- A `2!!` step on a clean strip (`intTEff ≤ 5π/6`) earns `600 * ddeg` on `[k, k + 3)`. -/
theorem isTwoBangStep_intCredit (hS : CleanStrip C r) (hT : intTEff C r ≤ 5 * Real.pi / 6)
    {k : ℕ} (hb : IsTwoBangStep C r k) :
    IntCreditV9 C r k 3 (600 * ddeg) := by
  obtain ⟨hk, h1, h2, hm, hext⟩ := hb
  have hcl : ∀ j, j ≤ intLen C r - 2 → CleanAt C r (0 + j) := fun j hj =>
    cleanAt_of_cleanStrip hS (by omega)
  obtain ⟨ctx, hτ, hU⟩ := SubStripCtx.exists_ofCleanWin hT (off := 0) (sz := intLen C r - 2)
    (by omega) hcl
  have hc1 : (ctx.U ⟨k, by omega⟩).card = 2 := by
    rw [hU]; simpa only [Nat.zero_add] using (v10ColState_st2_iff (k + 1)).mp h1
  have hc2 : (ctx.U ⟨k + 1, by omega⟩).card = 2 := by
    rw [hU]; simpa only [Nat.zero_add] using (v10ColState_st2_iff (k + 2)).mp h2
  have hk1 : (⟨k, by omega⟩ : Fin (intLen C r - 2)).val + 1 < intLen C r - 2 := by
    dsimp only; omega
  have hex : (ctx.subMergedExternal ⟨k, by omega⟩ hk1).card = 3 := by
    have heq : ctx.subMergedExternal ⟨k, by omega⟩ hk1 = mergedExternal C r (k + 1) := by
      unfold SubStripCtx.subMergedExternal mergedExternal mergedSupport
      rw [hU, hU]; simp only [Nat.zero_add]
    rw [heq]; exact hext
  have hconc := ctx.sub_two_bang_conc (i := ⟨k, by omega⟩) hk1 hc1 hc2
    (by simpa only [Nat.zero_add] using hm) hex
  rw [hτ, hτ, hτ] at hconc
  simp only [Nat.zero_add] at hconc
  refine ⟨win C r k 3, Finset.Subset.rfl, fun j _ => (deg4TriTri_iff_cleanAt j).mpr
    (cleanAt_of_cleanStrip hS (by omega)), ?_⟩
  change (600 : ℝ) * ddeg ≤ ∑ j ∈ win C r k 3, intConc C r j.val
  rw [sum_win k 3 (by omega) (fun i => intConc C r i)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
  linarith

/-! ### Exact subclass & sub-strip matching predicates for V10 classification -/

/-- Family tag corresponding to each single-defect endpoint kind. -/
def EndKind.familyTag : EndKind → FamilyTag
  | .a5 => .A5 | .ant => .Ant | .m5e => .m5e | .mnte => .mnte

/-- Sub-strip offset (`1` for right-clean `A5`/`Ant`, `0` for left-clean `m5e`/`mnte`). -/
def EndKind.subOff : EndKind → ℕ
  | .a5 | .ant => 1 | .m5e | .mnte => 0

/-- Sub-strip length (`n - 3` for `A5`/`Ant`, `n - 1` for `m5e`/`mnte`). -/
def EndKind.subSz : EndKind → ℕ → ℕ
  | .a5, n | .ant, n => n - 3 | .m5e, n | .mnte, n => n - 1

/-- Exact geometric subclass match for `clean_h1` (`CleanStrip`, no `.st3`). -/
def H1ClsMatches (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (cls : H1Cls) : Prop :=
  let s := v10RawState C r (intLen C r - 3)
  let lf := s.leftFree (intLen C r - 2)
  let rf := s.rightFree (intLen C r - 2)
  let hasP2 := ∃ k₀, V10H1Pipe2 C r k₀
  match cls with
  | .mid_bf => s.total = 1 ∧ lf = true ∧ rf = true ∧ hasP2
  | .mid_1x => s.total = 1 ∧ lf = true ∧ rf = true ∧ ¬ hasP2
  | .R_1tau => s.total = 1 ∧ lf = true ∧ rf = false ∧ 7 ≤ intLen C r ∧ R1TauAt C r (intLen C r - 5)
  | .R_02tau_bf => s.total = 1 ∧ lf = true ∧ rf = false ∧ ¬ (7 ≤ intLen C r ∧ R1TauAt C r (intLen C r - 5)) ∧ hasP2
  | .R_02tau_1x => s.total = 1 ∧ lf = true ∧ rf = false ∧ ¬ (7 ≤ intLen C r ∧ R1TauAt C r (intLen C r - 5)) ∧ ¬ hasP2
  | .L_1tau => s.total = 1 ∧ lf = false ∧ rf = true ∧ 7 ≤ intLen C r ∧ L1TauAt C r
  | .L_02tau_bf => s.total = 1 ∧ lf = false ∧ rf = true ∧ ¬ (7 ≤ intLen C r ∧ L1TauAt C r) ∧ hasP2
  | .L_02tau_1x => s.total = 1 ∧ lf = false ∧ rf = true ∧ ¬ (7 ≤ intLen C r ∧ L1TauAt C r) ∧ ¬ hasP2
  | .r0 => (s.total = 0 ∧ (lf = false ∨ rf = false) ∧ ((300 : ℤ) : ℝ) * ddeg ≤ intTEff C r) ∨
      (s.total = 1 ∧ lf = false ∧ rf = false)

/-- Exact geometric subclass match for `ch2A` (`CleanStrip`, no `.st3`). -/
def Ch2AClsMatches (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (cls : Ch2ACls) : Prop :=
  let s := v10RawState C r (intLen C r - 3)
  let lf := s.leftFree (intLen C r - 2)
  let rf := s.rightFree (intLen C r - 2)
  let isL1 (k₁ : ℕ) := k₁ = 1 ∧ v10ColState C r 1 = .st2
  let isR1 (k₂ : ℕ) := 5 ≤ intLen C r ∧ k₂ = intLen C r - 5 ∧ v10ColState C r (intLen C r - 2) = .st2
  match cls with
  | .r01 => s.total = 1 ∧ ((600 : ℤ) : ℝ) * ddeg ≤ intTEff C r
  | .mid_ov1x => s.total = 2 ∧ lf = true ∧ rf = true ∧ ¬ ∃ k₁ k₂, V10Ch2AD2b C r k₁ k₂
  | .R_ov1x => s.total = 2 ∧ lf = true ∧ rf = false ∧ ¬ ∃ k₁ k₂, V10Ch2AD2b C r k₁ k₂
  | .L_ov1x => s.total = 2 ∧ lf = false ∧ rf = true ∧ ¬ ∃ k₁ k₂, V10Ch2AD2b C r k₁ k₂
  | .LR_ov1x => s.total = 2 ∧ lf = false ∧ rf = false ∧ ¬ ∃ k₁ k₂, V10Ch2AD2b C r k₁ k₂
  | .mid_d2b => s.total = 2 ∧ lf = true ∧ rf = true ∧ ∃ k₁ k₂, V10Ch2AD2b C r k₁ k₂
  | .R_d2b_1tau => s.total = 2 ∧ lf = true ∧ rf = false ∧ ∃ k₁ k₂, V10Ch2AD2b C r k₁ k₂ ∧ isR1 k₂
  | .R_d2b_02tau => s.total = 2 ∧ lf = true ∧ rf = false ∧ ∃ k₁ k₂, V10Ch2AD2b C r k₁ k₂ ∧ ¬ isR1 k₂
  | .L_d2b_1tau => s.total = 2 ∧ lf = false ∧ rf = true ∧ ∃ k₁ k₂, V10Ch2AD2b C r k₁ k₂ ∧ isL1 k₁
  | .L_d2b_02tau => s.total = 2 ∧ lf = false ∧ rf = true ∧ ∃ k₁ k₂, V10Ch2AD2b C r k₁ k₂ ∧ ¬ isL1 k₁
  | .LR_d2b_TT => s.total = 2 ∧ lf = false ∧ rf = false ∧ ∃ k₁ k₂, V10Ch2AD2b C r k₁ k₂ ∧ isL1 k₁ ∧ isR1 k₂
  | .LR_d2b_TF => s.total = 2 ∧ lf = false ∧ rf = false ∧ ∃ k₁ k₂, V10Ch2AD2b C r k₁ k₂ ∧ isL1 k₁ ∧ ¬ isR1 k₂
  | .LR_d2b_FT => s.total = 2 ∧ lf = false ∧ rf = false ∧ ∃ k₁ k₂, V10Ch2AD2b C r k₁ k₂ ∧ ¬ isL1 k₁ ∧ isR1 k₂
  | .LR_d2b_FF => s.total = 2 ∧ lf = false ∧ rf = false ∧ ∃ k₁ k₂, V10Ch2AD2b C r k₁ k₂ ∧ ¬ isL1 k₁ ∧ ¬ isR1 k₂

/-- Exact geometric witness for `ch2B` (`CleanStrip`, first `.st3` at `Lm`, `r_disj = r_post = 0`, `total ≤ 2`). -/
def Ch2BMatches (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (lf rf : Bool) (Lm Rm : ℕ) : Prop :=
  (2 ≤ Lm → (v10RawState C r (Lm - 2)).total = 0) ∧
  (∀ (sz : ℕ) (ctxP : SubStripCtx C r (Lm + 2) sz),
    1 ≤ sz → Lm + 2 + sz + 2 = intLen C r →
    (∀ j : Fin (sz + 1), ctxP.τ j = intConc C r (Lm + 2 + j.val)) →
    (∀ i : Fin sz, ctxP.U i = v10Upper C r (Lm + 2 + i.val + 1)) →
    (ctxP.subRawState (sz - 1)).total = 0) ∧
  (v10RawState C r (intLen C r - 3)).total ≤ 2 ∧
  lf = (decide (2 ≤ Lm) && !(v10RawState C r (Lm - 1)).leftBusy &&
    decide ((v10RawState C r (Lm - 1)).inOneX.val ≠ 1)) ∧
  rf = (decide (2 ≤ Rm) && decide (v10ColState C r (intLen C r - 2) = .st2))

/-- Clean sub-strip alignment for a single-defect endpoint (`A5`/`Ant` right-clean, `m5e`/`mnte` left-clean). -/
def EndSubCtx (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (k : EndKind) (n : ℕ)
    (ctx : SubStripCtx C r k.subOff (k.subSz n)) : Prop :=
  (∀ j : Fin (k.subSz n + 1), ctx.τ j = intConc C r (k.subOff + j.val)) ∧
  (∀ i : Fin (k.subSz n), ctx.U i = v10Upper C r (k.subOff + i.val + 1))

/-- Exact sub-strip witness for `endH2` (`fl = false` at `D = 3`, else clean `ctx` with `total = 0` and exact `fl`). -/
def EndH2Matches (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (k : EndKind) (fl : Bool) (n : ℕ) : Prop :=
  (intLen C r = 3 → fl = false) ∧
  (4 ≤ intLen C r →
    ∃ ctx : SubStripCtx C r k.subOff (k.subSz n), EndSubCtx C r k n ctx ∧
      (ctx.subRawState (k.subSz n - 1)).total = 0 ∧
      fl = match k with
        | .a5 | .ant => (ctx.subRawState (k.subSz n - 1)).rightFree (k.subSz n)
        | .m5e | .mnte => (ctx.subRawState (k.subSz n - 1)).leftFree (k.subSz n))

/-- Exact sub-strip subclass match for `endH3` (`A5`, `Ant`, `m5e`, `mnte`). -/
def EndH3ClsMatches (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (k : EndKind) (n : ℕ) (ctx : SubStripCtx C r k.subOff (k.subSz n)) (cls : H3Cls) : Prop :=
  let sz := k.subSz n
  let s := ctx.subRawState (sz - 1)
  let free : Bool := match k with
    | .a5 | .ant => s.rightFree sz
    | .m5e | .mnte => s.leftFree sz
  let isBf : Prop :=
    ∃ k₀, k₀ + 1 < sz ∧ (ctx.subRawState k₀).total = 0 ∧ (ctx.subRawState (k₀ + 1)).total = 1 ∧
      ctx.SubIsPipe2Step k₀
  let isTau : Prop := match k with
    | .a5 | .ant =>
        ∃ k₀, k₀ + 1 < sz ∧ (ctx.subRawState k₀).total = 0 ∧ (ctx.subRawState (k₀ + 1)).total = 1 ∧
          ctx.SubIsPipe2Step k₀ ∧ s.age = 1 ∧ 2 ≤ sz ∧ ctx.subColState (sz - 1) = .st2
    | .m5e | .mnte =>
        ∃ k₀, k₀ + 1 < sz ∧ (ctx.subRawState k₀).total = 0 ∧ (ctx.subRawState (k₀ + 1)).total = 1 ∧
          ctx.SubIsPipe2Step k₀ ∧ k₀ = 1 ∧ 3 ≤ sz ∧ ctx.subColState 0 = .st2
  match cls with
  | .free_bf => s.total = 1 ∧ free = true ∧ isBf
  | .free_1x => s.total = 1 ∧ free = true ∧ ¬ isBf
  | .tau_bf => s.total = 1 ∧ free = false ∧ isTau
  | .r0 => s.total = 0 ∨ (s.total = 1 ∧ free = false ∧ ¬ isTau)

/-- Exact sub-strip alignment for `m5i` (`L4`, `R4`, `u5`). -/
def M5iSubCtx (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (L4 R4 : ℕ) (u5 : Plane) (ctxL : SubStripCtx C r 0 L4) (ctxR : SubStripCtx C r L4 R4) : Prop :=
  ctxL.subConc 0 (L4 + 1) + ctxR.subConc 0 (R4 + 1) + (600 : ℝ) * ddeg = intTEff C r ∧
  (∀ j : Fin (L4 + 1), ctxL.τ j = if j.val < L4 then intConc C r j.val else mid5GapL C r (L4 + 1) u5) ∧
  (∀ i : Fin L4, ctxL.U i = if i.val + 1 < L4 then v10Upper C r (i.val + 1) else (v10Upper C r (i.val + 1)).erase u5) ∧
  (∀ j : Fin (R4 + 1), ctxR.τ j = if j.val = 0 then mid5GapR C r (L4 + 1) u5 else intConc C r (L4 + j.val)) ∧
  (∀ i : Fin R4, ctxR.U i = if i.val = 0 then (v10Upper C r (L4 + 1)).erase u5 else v10Upper C r (L4 + i.val + 1))

/-- Exact `h = 2` sub-strip witness for `m5i` (`total = 0` on both sides and exact `lf`/`rf`). -/
def M5iH2Matches (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (lf rf : Bool) (L4 R4 : ℕ) (u5 : Plane) : Prop :=
  ∃ (ctxL : SubStripCtx C r 0 L4) (ctxR : SubStripCtx C r L4 R4),
    M5iSubCtx C r L4 R4 u5 ctxL ctxR ∧
    (ctxL.subRawState (L4 - 1)).total = 0 ∧ (ctxR.subRawState (R4 - 1)).total = 0 ∧
    lf = (if L4 = 1 then decide (ctxL.subColState 0 = .st2) else (ctxL.subRawState (L4 - 1)).leftFree L4) ∧
    rf = (if R4 = 1 then decide (ctxR.subColState 0 = .st2) else (ctxR.subRawState (R4 - 1)).rightFree R4)

/-- Left sub-strip alignment for `mnti` (`L4`, `wA`). -/
def MntiLeftCtx (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (L4 : ℕ) (wA : Plane) (ctxL : SubStripCtx C r 0 L4) : Prop :=
  (∀ j : Fin (L4 + 1), ctxL.τ j = if j.val < L4 then intConc C r j.val else mid5GapL C r (L4 + 1) wA) ∧
  (∀ i : Fin L4, ctxL.U i = if i.val + 1 < L4 then v10Upper C r (i.val + 1) else (v10Upper C r (i.val + 1)).erase wA)

/-- Right sub-strip alignment for `mnti` (`L4`, `R4`, `wB`). -/
def MntiRightCtx (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (L4 R4 : ℕ) (wB : Plane) (ctxR : SubStripCtx C r (L4 + 1) R4) : Prop :=
  (∀ j : Fin (R4 + 1), ctxR.τ j = if j.val = 0 then mid5GapR C r (L4 + 2) wB else intConc C r (L4 + 1 + j.val)) ∧
  (∀ i : Fin R4, ctxR.U i = if i.val = 0 then (v10Upper C r (L4 + 2)).erase wB else v10Upper C r (L4 + 1 + i.val + 1))

/-- Exact `h = 2` sub-strip witness for `mnti` (`total = 0` and exact `lf`/`rf` on both sides). -/
def MntiH2Matches (C : OuterBoundary M.X) (r : Fin (numIntervals C))
    (lf rf : Bool) (L4 R4 : ℕ) (wA wB : Plane) : Prop :=
  (L4 = 0 → lf = false) ∧
  (1 ≤ L4 → ∃ ctxL : SubStripCtx C r 0 L4, MntiLeftCtx C r L4 wA ctxL ∧
    (ctxL.subRawState (L4 - 1)).total = 0 ∧
    lf = (decide (2 ≤ L4) && (ctxL.subRawState (L4 - 1)).leftFree L4)) ∧
  (R4 = 0 → rf = false) ∧
  (1 ≤ R4 → ∃ ctxR : SubStripCtx C r (L4 + 1) R4, MntiRightCtx C r L4 R4 wB ctxR ∧
    (ctxR.subRawState (R4 - 1)).total = 0 ∧
    rf = (decide (2 ≤ R4) && (ctxR.subRawState (R4 - 1)).rightFree R4))

/-! ### Explicit uncovered-case refutation predicate (`SingleIntervalRefuted`) -/

/-- Exact geometric witnesses for every non-M1 finite hole and infinite tail not present in the
510-node v10 catalog; discharged directly in `OuterClassify.lean` via `OuterV10ExecWin` and
`CertRule_Tails*`. -/
inductive SingleIntervalRefuted (C : OuterBoundary M.X) (r : Fin (numIntervals C)) : Prop where
  /-- Uncovered `clean_h0` (`D ∉ {7, 8, 9, 15}`, or broken flank with `intTEff < 300*ddeg`). -/
  | clean_h0 (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
      (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
      (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
      (htot : (v10RawState C r (intLen C r - 3)).total = 0)
      (hmiss : cleanH0Canon (intLen C r) = none ∨
        ((v10RawState C r (intLen C r - 3)).leftFree (intLen C r - 2) = false ∨
         (v10RawState C r (intLen C r - 3)).rightFree (intLen C r - 2) = false) ∧
        intTEff C r < ((300 : ℤ) : ℝ) * ddeg) :
      SingleIntervalRefuted C r
  /-- Uncovered `clean_h1` (`s.total ≤ 1`, exact `H1ClsMatches`, not in `cleanH1Canon cls D`, not absorbed into `ch2A`). -/
  | clean_h1 (cls : H1Cls) (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
      (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
      (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
      (htot : (v10RawState C r (intLen C r - 3)).total ≤ 1)
      (hcls : H1ClsMatches C r cls)
      (hT6 : intTEff C r < ((600 : ℤ) : ℝ) * ddeg ∨ ch2ACanon .r01 (intLen C r) = none)
      (hmiss : cleanH1Canon cls (intLen C r) = none) :
      SingleIntervalRefuted C r
  /-- Uncovered `ch2A` (`s.total ≤ 2`, no `.st3`, exact `Ch2AClsMatches`, `ch2ACanon cls D = none`). -/
  | ch2A (cls : Ch2ACls) (hS : CleanStrip C r) (hD : 3 ≤ intLen C r)
      (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
      (hno3 : ∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3)
      (htot : (v10RawState C r (intLen C r - 3)).total ≤ 2)
      (hcls : Ch2AClsMatches C r cls)
      (hmiss : ch2ACanon cls (intLen C r) = none) :
      SingleIntervalRefuted C r
  /-- Uncovered `ch2B` (first `.st3` at `Lm`, `D = Lm + Rm + 3`, `r_disj = r_post = 0`, missing pair). -/
  | ch2B (lf rf : Bool) (Lm Rm : ℕ) (hS : CleanStrip C r) (hD : intLen C r = Lm + Rm + 3)
      (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
      (hcol3 : Col3At C r Lm) (hfirst : ∀ m < Lm, v10ColState C r (m + 1) ≠ .st3)
      (hch2b : Ch2BMatches C r lf rf Lm Rm)
      (hmiss : ch2BCanon lf rf Lm Rm = none) :
      SingleIntervalRefuted C r
  /-- Uncovered single-defect endpoint `h = 2` (`A5`, `Ant`, `m5e`, `mnte`, `intTEff < 900*ddeg`). -/
  | endH2 (k : EndKind) (fl : Bool) (n : ℕ)
      (hfam : IntervalNodeFamily C r k.familyTag)
      (hD : intLen C r = k.lenOf n) (hT : intTEff C r < ((900 : ℤ) : ℝ) * ddeg)
      (hflags : IntervalFlags C r false k.t0 k.tL)
      (hsub : EndH2Matches C r k fl n)
      (hmiss : endH2Canon k fl n = none) :
      SingleIntervalRefuted C r
  /-- Uncovered single-defect endpoint `h = 3` (`A5`, `Ant`, `m5e`, `mnte`, `900 ≤ intTEff < 1200`). -/
  | endH3 (k : EndKind) (cls : H3Cls) (n : ℕ)
      (hfam : IntervalNodeFamily C r k.familyTag)
      (hD : intLen C r = k.lenOf n)
      (hTlo : ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r) (hThi : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
      (hflags : IntervalFlags C r false k.t0 k.tL)
      (hsub : 4 ≤ intLen C r →
        ∃ ctx : SubStripCtx C r k.subOff (k.subSz n), EndSubCtx C r k n ctx ∧ EndH3ClsMatches C r k n ctx cls)
      (hmissSet : endH3SetCanon k n = none) (hmissCls : endH3ClsCanon k cls n = none) :
      SingleIntervalRefuted C r
  /-- Uncovered double-end (`E5_5`, `E5_nt`, `Ent_5`, `Ent_nt`, `k = D - 3`, missing `k`). -/
  | doubleEnd (t0 tL : Bool) (k : ℕ) (hDE : DoubleEnd C r) (hD : intLen C r = k + 3)
      (hThi : intTEff C r < ((1500 : ℤ) : ℝ) * ddeg)
      (hflags : IntervalFlags C r false t0 tL)
      (hmiss : doubleEndCanon t0 tL k = none) :
      SingleIntervalRefuted C r
  /-- Uncovered `m5i` (`h = 2`, both sub-strips `total = 0`, missing `(lf, rf, L4, R4)`). -/
  | m5i (lf rf : Bool) (L4 R4 : ℕ) (u5 : Plane)
      (hfam : IntervalNodeFamily C r .m5i) (hL4 : 1 ≤ L4) (hR4 : 1 ≤ R4)
      (hD : intLen C r = L4 + R4 + 2) (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
      (d : OuterV10CornerCompose.M5CornerData C r L4 u5)
      (hsub : M5iH2Matches C r lf rf L4 R4 u5)
      (hmiss : m5iCanon lf rf L4 R4 = none) :
      SingleIntervalRefuted C r
  /-- Uncovered `mnti` (`h = 2`, both sub-strips `total = 0`, missing `(is33, lf, rf, L4, R4)`). -/
  | mnti (is33 lf rf : Bool) (L4 R4 : ℕ) (wA wB : Plane)
      (hfam : IntervalNodeFamily C r .mnti) (hD : intLen C r = L4 + R4 + 3)
      (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
      (d : MntiCornerData C r L4 wA wB) (h33 : is33 = true ↔ IsOnly33 C r L4 wA wB)
      (hsub : MntiH2Matches C r lf rf L4 R4 wA wB)
      (hmiss : mntiCanon is33 lf rf L4 R4 = none) :
      SingleIntervalRefuted C r

/-! ### Complete semantic predicate `NodeSemanticsV10` across all 510 lifted IDs -/

/-- Geometric semantics for an `S3_hi` canonical ID (`352, 353, 354, 355, 357, 359, 361`),
explicitly separating Case A (clean strip, no `.st3`, incl. `2!!`+disjoint defect & `V10S3Pipe2Triple`),
Case B (clean strip with anchored `.st3` `m_anc` + disjoint `L1TauAt`/`R1TauAt`), `m5i+1def`, and `mnti+1def`. -/
def S3HiSem (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (cid : ℕ) : Prop :=
  intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
  LeftAnchorOK C r ∧ RightAnchorOK C r ∧
  -- Branch 1A: Clean strip, no `.st3`
  ((CleanStrip C r ∧ 3 ≤ intLen C r ∧ (∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3) ∧
    ∃ lf rf : Bool,
      ((cid = 359 ∨ cid = 361) ↔ lf = true) ∧
      ((cid = 357 ∨ cid = 361) ↔ rf = true) ∧
      ((cid = 352 ∨ cid = 353 ∨ cid = 354 ∨ cid = 355) → lf = false ∧ rf = false) ∧
      (lf = true → LFreeAt C r) ∧
      (rf = true → RFreeAt C r (intLen C r - 3)) ∧
      ((cid = 353 ∨ cid = 355) → L1TauAt C r) ∧
      ((cid = 354 ∨ cid = 355) → 5 ≤ intLen C r ∧ R1TauAt C r (intLen C r - 5)) ∧
      (((v10RawState C r (intLen C r - 3)).total = 3 ∧
        lf = (v10RawState C r (intLen C r - 3)).leftFree (intLen C r - 2) ∧
        rf = (v10RawState C r (intLen C r - 3)).rightFree (intLen C r - 2) ∧
        ((cid = 352 ∨ cid = 353 ∨ cid = 354 ∨ cid = 355) →
          ((cid = 353 ∨ cid = 355) ↔
            ∃ k₁ k₂ k₃, V10S3Pipe2Triple C r k₁ k₂ k₃ ∧ k₁ = 1 ∧ v10ColState C r 1 = .st2) ∧
          ((cid = 354 ∨ cid = 355) ↔
            ∃ k₁ k₂ k₃, V10S3Pipe2Triple C r k₁ k₂ k₃ ∧ 5 ≤ intLen C r ∧
              k₃ = intLen C r - 5 ∧ v10ColState C r (intLen C r - 2) = .st2))) ∨
       (∃ k_b, IsTwoBangStep C r k_b ∧ cid ≠ 353 ∧ cid ≠ 354 ∧ cid ≠ 355 ∧
         ((2 ≤ k_b ∧ 1 ≤ (v10RawState C r (k_b - 2)).total ∧
           lf = !(v10RawState C r (k_b - 2)).leftBusy ∧
           rf = (decide (k_b + 3 ≤ intLen C r - 3) && decide (v10ColState C r (intLen C r - 2) = .st2))) ∨
          ∃ (sz : ℕ) (ctx : SubStripCtx C r (k_b + 3) sz),
            1 ≤ sz ∧ (∀ j : Fin (sz + 1), ctx.τ j = intConc C r (k_b + 3 + j.val)) ∧
            (∀ i : Fin sz, ctx.U i = v10Upper C r (k_b + 3 + i.val + 1)) ∧
            (ctx.subRawState (sz - 1)).total = 1 ∧
            lf = (decide (2 ≤ k_b) && decide (v10ColState C r 1 = .st2)) ∧
            rf = (decide (k_b + 3 + sz + 2 = intLen C r) && (ctx.subRawState (sz - 1)).rightFree sz))))) ∨
  -- Branch 1B: Clean strip with anchored `.st3` (`m_anc` with optional adjacent re-anchor)
   (CleanStrip C r ∧ 3 ≤ intLen C r ∧
    ∃ (m_anc : ℕ) (lf rf : Bool), m_anc < intLen C r - 2 ∧ Col3At C r m_anc ∧
      ((cid = 359 ∨ cid = 361) ↔ lf = true) ∧
      ((cid = 357 ∨ cid = 361) ↔ rf = true) ∧
      ((cid = 352 ∨ cid = 353 ∨ cid = 354 ∨ cid = 355) →
        lf = false ∧ rf = false ∧
        ((cid = 353 ∨ cid = 355) ↔ 4 ≤ m_anc ∧ L1TauAt C r) ∧
        ((cid = 354 ∨ cid = 355) ↔ m_anc + 2 ≤ intLen C r - 5 ∧ R1TauAt C r (intLen C r - 5))) ∧
      (lf = true → 2 ≤ m_anc ∧ LFreeAt C r) ∧
      (rf = true → m_anc + 2 ≤ intLen C r - 3 ∧ RFreeAt C r (intLen C r - 3)) ∧
      ((cid = 353 ∨ cid = 355) → 4 ≤ m_anc ∧ L1TauAt C r) ∧
      ((cid = 354 ∨ cid = 355) → m_anc + 2 ≤ intLen C r - 5 ∧ R1TauAt C r (intLen C r - 5))) ∨
  -- Branch 2: Interior degree-5 corner (`m5i`) + 1 sub-strip defect
   (IntervalNodeFamily C r .m5i ∧
    ∃ (L4 R4 : ℕ) (u5 : Plane) (ctxL : SubStripCtx C r 0 L4) (ctxR : SubStripCtx C r L4 R4) (lf rf : Bool),
      1 ≤ L4 ∧ 1 ≤ R4 ∧ intLen C r = L4 + R4 + 2 ∧
      OuterV10CornerCompose.M5CornerData C r L4 u5 ∧ M5iSubCtx C r L4 R4 u5 ctxL ctxR ∧
      (ctxL.subRawState (L4 - 1)).total + (ctxR.subRawState (R4 - 1)).total = 1 ∧
      lf = (decide (2 ≤ L4) && (ctxL.subRawState (L4 - 1)).leftFree L4) ∧
      rf = (decide (2 ≤ R4) && (ctxR.subRawState (R4 - 1)).rightFree R4) ∧
      cid ≠ 355 ∧
      ((cid = 359 ∨ cid = 361) ↔ lf = true) ∧
      ((cid = 357 ∨ cid = 361) ↔ rf = true) ∧
      ((cid = 352 ∨ cid = 353 ∨ cid = 354) →
        lf = false ∧ rf = false ∧
        (cid = 353 ↔ 4 ≤ L4 ∧ L1TauAt C r) ∧
        (cid = 354 ↔ ¬ (4 ≤ L4 ∧ L1TauAt C r) ∧ 3 ≤ R4 ∧
          ctxR.SubIsPipe2Step (R4 - 3) ∧ RFreeAt C r (intLen C r - 3))) ∧
      (lf = true → 2 ≤ L4 ∧ LFreeAt C r) ∧
      (rf = true → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3))) ∨
  -- Branch 3: Interior non-triangular edge (`mnti`) + 1 sub-strip defect
   (IntervalNodeFamily C r .mnti ∧
    ∃ (L4 R4 : ℕ) (wA wB : Plane) (totL totR : ℕ) (lf rf : Bool),
      intLen C r = L4 + R4 + 3 ∧ MntiCornerData C r L4 wA wB ∧
      totL + totR = 1 ∧
      (L4 = 0 → totL = 0 ∧ lf = false) ∧
      (1 ≤ L4 → ∃ ctxL : SubStripCtx C r 0 L4, MntiLeftCtx C r L4 wA ctxL ∧
        (ctxL.subRawState (L4 - 1)).total = totL ∧
        lf = (decide (2 ≤ L4) && (ctxL.subRawState (L4 - 1)).leftFree L4)) ∧
      (R4 = 0 → totR = 0 ∧ rf = false) ∧
      (1 ≤ R4 → ∃ ctxR : SubStripCtx C r (L4 + 1) R4, MntiRightCtx C r L4 R4 wB ctxR ∧
        (ctxR.subRawState (R4 - 1)).total = totR ∧
        rf = (decide (2 ≤ R4) && (ctxR.subRawState (R4 - 1)).rightFree R4)) ∧
      cid ≠ 355 ∧
      ((cid = 359 ∨ cid = 361) ↔ lf = true) ∧
      ((cid = 357 ∨ cid = 361) ↔ rf = true) ∧
      ((cid = 352 ∨ cid = 353 ∨ cid = 354) →
        lf = false ∧ rf = false ∧
        (cid = 353 ↔ 4 ≤ L4 ∧ L1TauAt C r) ∧
        (cid = 354 ↔ ¬ (4 ≤ L4 ∧ L1TauAt C r) ∧
          ∃ ctxR : SubStripCtx C r (L4 + 1) R4, MntiRightCtx C r L4 R4 wB ctxR ∧
            3 ≤ R4 ∧ ctxR.SubIsPipe2Step (R4 - 3) ∧ RFreeAt C r (intLen C r - 3))) ∧
      (lf = true → 2 ≤ L4 ∧ LFreeAt C r) ∧
      (rf = true → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3))))

/-- Canonical geometric semantics body for non-M1, non-sink canonical IDs (`cid = v10DPCanon nodeId`). -/
def V10CanonBody (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (cid : ℕ) : Prop :=
  (cid = 0 ∧ IntervalNodeFamily C r .triD1) ∨
  (cleanH0Canon (intLen C r) = some cid ∧ CleanStrip C r ∧ 3 ≤ intLen C r ∧
    intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
    (∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3) ∧
    (v10RawState C r (intLen C r - 3)).total = 0 ∧
    (v10RawState C r (intLen C r - 3)).leftFree (intLen C r - 2) = true ∧
    (v10RawState C r (intLen C r - 3)).rightFree (intLen C r - 2) = true ∧
    LFreeAt C r ∧ RFreeAt C r (intLen C r - 3)) ∨
  (∃ cls : H1Cls, cleanH1Canon cls (intLen C r) = some cid ∧ CleanStrip C r ∧
    3 ≤ intLen C r ∧ intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
    (∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3) ∧
    (v10RawState C r (intLen C r - 3)).total ≤ 1 ∧ H1ClsMatches C r cls ∧
    (cls.flL = .plain → LFreeAt C r) ∧
    (cls.flR = .plain → RFreeAt C r (intLen C r - 3)) ∧
    (cls = .L_1tau → L1TauAt C r) ∧
    (cls = .R_1tau → 5 ≤ intLen C r ∧ R1TauAt C r (intLen C r - 5))) ∨
  (∃ cls : Ch2ACls, ch2ACanon cls (intLen C r) = some cid ∧ CleanStrip C r ∧
    3 ≤ intLen C r ∧ intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
    (∀ m < intLen C r - 2, v10ColState C r (m + 1) ≠ .st3) ∧
    (v10RawState C r (intLen C r - 3)).total ≤ 2 ∧ Ch2AClsMatches C r cls ∧
    (cls.flL = .plain → LFreeAt C r) ∧
    (cls.flR = .plain → RFreeAt C r (intLen C r - 3)) ∧
    ((cls = .L_d2b_1tau ∨ cls = .LR_d2b_TF ∨ cls = .LR_d2b_TT) → L1TauAt C r) ∧
    ((cls = .R_d2b_1tau ∨ cls = .LR_d2b_FT ∨ cls = .LR_d2b_TT) →
      5 ≤ intLen C r ∧ R1TauAt C r (intLen C r - 5))) ∨
  (∃ lf rf Lm Rm, ch2BCanon lf rf Lm Rm = some cid ∧ CleanStrip C r ∧
    intLen C r = Lm + Rm + 3 ∧ intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
    Col3At C r Lm ∧ (∀ m < Lm, v10ColState C r (m + 1) ≠ .st3) ∧
    Ch2BMatches C r lf rf Lm Rm ∧
    (lf = true → 2 ≤ Lm ∧ LFreeAt C r) ∧
    (rf = true → 2 ≤ Rm ∧ RFreeAt C r (intLen C r - 3))) ∨
  (∃ k fl n, endH2Canon k fl n = some cid ∧ IntervalNodeFamily C r k.familyTag ∧
    intLen C r = k.lenOf n ∧ intTEff C r < ((900 : ℤ) : ℝ) * ddeg ∧
    EndH2Matches C r k fl n ∧
    (k.h2FlL fl = .plain → LFreeAt C r) ∧
    (k.h2FlR fl = .plain → RFreeAt C r (intLen C r - 3))) ∨
  (∃ k n, endH3SetCanon k n = some cid ∧ IntervalNodeFamily C r k.familyTag ∧
    intLen C r = k.lenOf n ∧
    ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
    (4 ≤ intLen C r →
      ∃ ctx : SubStripCtx C r k.subOff (k.subSz n), EndSubCtx C r k n ctx ∧
        (ctx.subRawState (k.subSz n - 1)).total ≤ 1)) ∨
  (∃ k cls n, endH3ClsCanon k cls n = some cid ∧ IntervalNodeFamily C r k.familyTag ∧
    intLen C r = k.lenOf n ∧
    ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧ intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
    (4 ≤ intLen C r →
      ∃ ctx : SubStripCtx C r k.subOff (k.subSz n), EndSubCtx C r k n ctx ∧
        EndH3ClsMatches C r k n ctx cls) ∧
    (k.h3FlL cls = .plain → LFreeAt C r) ∧
    (k.h3FlR cls = .plain → RFreeAt C r (intLen C r - 3)) ∧
    (k.h3FlL cls = .twoTau (-265) → H3OneTwoTauL C r) ∧
    (k.h3FlR cls = .twoTau (-265) → 5 ≤ intLen C r ∧ H3OneTwoTauR C r (intLen C r - 5))) ∨
  (∃ t0 tL k, doubleEndCanon t0 tL k = some cid ∧ DoubleEnd C r ∧
    intLen C r = k + 3 ∧ intTEff C r < ((1500 : ℤ) : ℝ) * ddeg ∧
    ¬ LeftAnchorOK C r ∧ ¬ RightAnchorOK C r ∧ IntervalFlags C r false t0 tL) ∨
  (∃ lf rf L4 R4 u5, m5iCanon lf rf L4 R4 = some cid ∧ IntervalNodeFamily C r .m5i ∧
    1 ≤ L4 ∧ 1 ≤ R4 ∧ intLen C r = L4 + R4 + 2 ∧ intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧
    OuterV10CornerCompose.M5CornerData C r L4 u5 ∧ M5iH2Matches C r lf rf L4 R4 u5 ∧
    (lf = true → (L4 = 1 ∧ Mid5LawAL C r u5) ∨ (2 ≤ L4 ∧ LFreeAt C r)) ∧
    (rf = true → (R4 = 1 ∧ Mid5LawAR C r L4 u5) ∨ (2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3)))) ∨
  (∃ is33 lf rf L4 R4 wA wB, mntiCanon is33 lf rf L4 R4 = some cid ∧
    IntervalNodeFamily C r .mnti ∧ intLen C r = L4 + R4 + 3 ∧
    intTEff C r < ((1200 : ℤ) : ℝ) * ddeg ∧ MntiCornerData C r L4 wA wB ∧
    (is33 = true ↔ IsOnly33 C r L4 wA wB) ∧ MntiH2Matches C r lf rf L4 R4 wA wB ∧
    (lf = true → 2 ≤ L4 ∧ LFreeAt C r) ∧
    (rf = true → 2 ≤ R4 ∧ RFreeAt C r (intLen C r - 3))) ∨
  (cid ∈ ([352, 353, 354, 355, 357, 359, 361] : List ℕ) ∧ S3HiSem C r cid)

/-- **Complete per-node geometric semantics across all 510 lifted IDs (`0..509`).**
Exposes exact family, length, corner, flank, and control preconditions for downstream
`OuterRuleSound.lean` execution via `OuterV10ExecWin`, `OuterV10CornerCompose`, and `OuterWinInv3`. -/
def NodeSemanticsV10 (C : OuterBoundary M.X) (r : Fin (numIntervals C)) (nodeId : ℕ) : Prop :=
  let m := V10ExpectedMeta nodeId
  let cid := v10DPCanon nodeId
  nodeId < 510 ∧
  (if m.isM1 then
    IsM1Edge C r ∧ IntervalNodeOK C m.geom r
  else if m.isSink then
    (if nodeId = 363 then ((1500 : ℤ) : ℝ) * ddeg ≤ intTEff C r
     else ((1200 : ℤ) : ℝ) * ddeg ≤ intTEff C r ∧
       (m.leftAnc = 1 → LeftAnchorOK C r) ∧ (m.rightAnc = 1 → RightAnchorOK C r))
  else
    IntervalNodeOK C m.geom r ∧ V10CanonBody C r cid)

/-! ### Realization + semantic lifting helpers and master family classifiers -/

set_option maxRecDepth 4000 in
theorem v10_lift_flags (i : Fin 510) :
    (V10CanonSpec (v10DPCanon i.val) → (V10ExpectedMeta i.val).isM1 = false) ∧
    ((V10ExpectedMeta i.val).isSink = true →
      (V10ExpectedMeta i.val).W_lo ≤ -600 ∧
      v10DPCanon i.val ∈ ([249, 250, 352, 357, 359, 361, 363] : List ℕ)) := by
  revert i; decide

set_option maxRecDepth 4000 in
theorem doubleEndCanon_not_sink {t0 tL : Bool} {k cid : ℕ} (h : doubleEndCanon t0 tL k = some cid) :
    cid ∉ ([249, 250, 352, 357, 359, 361, 363] : List ℕ) :=
  (v10Lookup_spec (P := fun c => c ∉ ([249, 250, 352, 357, 359, 361, 363] : List ℕ))
    (Q := fun _ _ => True) h (by cases t0 <;> cases tL <;> decide)).1

theorem nodeSem_of_realized_canon {q : V10ClassRecord} {cid : ℕ}
    (hq : V10RealizedRecord C r q) (hcid : v10DPCanon q.cls.nodeId = cid)
    (hspec : V10CanonSpec cid)
    (hns : (V10ExpectedMeta q.cls.nodeId).isSink = false)
    (hbody : V10CanonBody C r cid) :
    NodeSemanticsV10 C r q.cls.nodeId := by
  have hm1 : (V10ExpectedMeta q.cls.nodeId).isM1 = false :=
    (v10_lift_flags ⟨q.cls.nodeId, hq.agrees.hid⟩).1 (hcid ▸ hspec)
  have hgeom : IntervalNodeOK C (V10ExpectedMeta q.cls.nodeId).geom r :=
    hq.agrees.hgeom ▸ hq.ok.hgeom (hq.agrees.hsink.trans hns)
  refine ⟨hq.agrees.hid, ?_⟩
  simp only [hm1, hns, Bool.false_eq_true, ite_false, hcid]
  exact ⟨hgeom, hbody⟩

theorem realize_hasMeta_sem {cid : ℕ} {W : ℤ} {flL flR : V10FlankMeta} {la ra : ℕ} {t0 tL : Bool}
    (hm : V10CanonHasMeta cid W flL flR la ra t0 tL)
    {sL sR : ℝ} {V U : Finset Plane}
    (hcert : V9Cert C r W flL.tag flR.tag sL sR V U)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg)
    (hflags : IntervalFlags C r false t0 tL)
    (hdmin : (V10ExpectedMeta cid).dMin ≤ intLen C r)
    (hLA : la = 1 → LeftAnchorOK C r) (hRA : ra = 1 → RightAnchorOK C r)
    (hbody : V10CanonBody C r cid) :
    ∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10 C r q.cls.nodeId := by
  have hcap : intTEff C r < (((if la == 1 && ra == 1 then (1200 : ℤ) else (1500 : ℤ)) : ℤ) : ℝ) * ddeg := by
    split_ifs <;> (push_cast at hT ⊢; linarith [ddeg_pos])
  obtain ⟨q, hq, hcid⟩ := realize_of_hasMeta hm hcert hcap hflags hdmin hLA hRA
  have hns : (V10ExpectedMeta q.cls.nodeId).isSink = false := by
    by_contra hs
    have hW := ((v10_lift_flags ⟨q.cls.nodeId, hq.agrees.hid⟩).2 (Bool.eq_true_of_not_eq_false hs)).1
    dsimp only at hW
    have hge := hq.ok.hzone.intTEff_ge
    rw [hq.agrees.hW] at hge
    have h12 : ((1200 : ℤ) : ℝ) ≤ ((600 - (V10ExpectedMeta q.cls.nodeId).W_lo : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (1200 : ℤ) ≤ 600 - (V10ExpectedMeta q.cls.nodeId).W_lo)
    nlinarith [ddeg_pos]
  exact ⟨q, hq, nodeSem_of_realized_canon hq hcid hm.1 hns hbody⟩

/-- 1. Master classifier for double-end intervals (`¬LeftAnchorOK`, `¬RightAnchorOK`, `intTEff < 1500*ddeg`). -/
theorem classify_doubleEnd (hm : ¬ IsM1Edge C r) (hLA : ¬ LeftAnchorOK C r)
    (hRA : ¬ RightAnchorOK C r) (hT : intTEff C r < ((1500 : ℤ) : ℝ) * ddeg) :
    (∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) ∨
      SingleIntervalRefuted C r := by
  rcases doubleEnd_of_not_anchors_lt_150 hm hLA hRA hT with h2 | hDE
  · exact absurd h2 (intLen_ne_two C r)
  obtain ⟨isM, t0, tL, hfl⟩ := exists_intervalFlags C r
  have hm0 : isM = false := by
    cases h : isM with
    | false => rfl
    | true => exact absurd (hfl.hm1.mp h) hm
  subst hm0
  set k := intLen C r - 3
  have hD : intLen C r = k + 3 := by have := hDE.hlen; omega
  cases hcid : doubleEndCanon t0 tL k with
  | none => exact Or.inr (.doubleEnd t0 tL k hDE hD hT hfl hcid)
  | some cid =>
    obtain ⟨hmeta, hdmin⟩ := doubleEndCanon_meta hcid
    obtain ⟨q, hq, hqc⟩ := realize_of_hasMeta hmeta (band_120_cert hDE.hT)
      (by simpa using hT) hfl (by omega) (by intro h; cases h) (by intro h; cases h)
    have hns : (V10ExpectedMeta q.cls.nodeId).isSink = false := by
      by_contra hs
      have hmem := ((v10_lift_flags ⟨q.cls.nodeId, hq.agrees.hid⟩).2 (Bool.eq_true_of_not_eq_false hs)).2
      rw [hqc] at hmem
      exact doubleEndCanon_not_sink hcid hmem
    exact Or.inl ⟨q, hq, nodeSem_of_realized_canon hq hqc hmeta.1 hns
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨t0, tL, k, hcid, hDE, hD, hT, hLA, hRA, hfl⟩)))))))))⟩

/-- Helper: `intTEff < 1200 * ddeg` implies `intTEff ≤ 5π/6`. -/
lemma intTEff_le_five_pi_div_six (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) :
    intTEff C r ≤ 5 * Real.pi / 6 := by
  have hpi := pi_div_three_eq_ddeg; push_cast at hT; linarith [Real.pi_pos]

/-- Helper: clean `SubStripCtx` subConc is bounded by `cleanConc C r`. -/
lemma subStrip_subConc_le_cleanConc {off sz : ℕ} {ctx : SubStripCtx C r off sz}
    (hclean : ∀ j, j ≤ sz → CleanAt C r (off + j))
    (hτ : ∀ j : Fin (sz + 1), ctx.τ j = intConc C r (off + j.val)) :
    ctx.subConc 0 (sz + 1) ≤ cleanConc C r := by
  have hM := ctx.hM
  let f : Fin (sz + 1) → Fin (intLen C r - 1) := fun j => ⟨off + j.val, by omega⟩
  have hfinj : Function.Injective f := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp only [f] at this; omega)
  have hcred : ConcCredit C r (Finset.univ.image f) (ctx.subConc 0 (sz + 1)) := by
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact (deg4TriTri_iff_cleanAt _).mpr (hclean j.val (by omega))
    · rw [Finset.sum_image (fun a _ b _ h => hfinj h)]
      unfold SubStripCtx.subConc
      apply le_of_eq; apply Finset.sum_congr rfl; intro j _
      simp only [Nat.zero_add, Nat.zero_le, true_and, j.isLt, ite_true, hτ, f]; rfl
  exact concCredit_le_cleanConc hcred

/-- 2. Master classifier for single-defect endpoint families (`A5`, `Ant`, `m5e`, `mnte`, `intTEff < 1200*ddeg`). -/
theorem classify_end (k : EndKind) (hfam : IntervalNodeFamily C r k.familyTag)
    (hT : intTEff C r < ((1200 : ℤ) : ℝ) * ddeg) :
    (∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) ∨
      SingleIntervalRefuted C r := by
  have hT56 := intTEff_le_five_pi_div_six hT
  have hbase0 : k.familyTag.baseW = 0 := by cases k <;> rfl
  have hclean_lt : cleanConc C r < 600 * ddeg := by
    have hge := family_intTEff_ge_cleanConc hfam
    rw [hbase0] at hge; push_cast at hge hT; linarith
  have hflags : IntervalFlags C r false k.t0 k.tL := by
    cases k <;> exact hfam.flags_of rfl
  have hbodyH2 : ∀ fl n cid, endH2Canon k fl n = some cid → intLen C r = k.lenOf n →
      intTEff C r < ((900 : ℤ) : ℝ) * ddeg → EndH2Matches C r k fl n →
      (k.h2FlL fl = .plain → LFreeAt C r) → (k.h2FlR fl = .plain → RFreeAt C r (intLen C r - 3)) →
      V10CanonBody C r cid := fun fl n cid hc hD hT9 hsub hL hR =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, fl, n, hc, hfam, hD, hT9, hsub, hL, hR⟩)))))
  have hbodySet : ∀ n cid, endH3SetCanon k n = some cid → intLen C r = k.lenOf n →
      ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r →
      (4 ≤ intLen C r → ∃ ctx : SubStripCtx C r k.subOff (k.subSz n), EndSubCtx C r k n ctx ∧
        (ctx.subRawState (k.subSz n - 1)).total ≤ 1) →
      V10CanonBody C r cid := fun n cid hc hD hT9 hsub =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, n, hc, hfam, hD, hT9, hT, hsub⟩))))))
  have hbodyCls : ∀ cls n cid, endH3ClsCanon k cls n = some cid → intLen C r = k.lenOf n →
      ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r →
      (4 ≤ intLen C r → ∃ ctx : SubStripCtx C r k.subOff (k.subSz n), EndSubCtx C r k n ctx ∧
        EndH3ClsMatches C r k n ctx cls) →
      (k.h3FlL cls = .plain → LFreeAt C r) → (k.h3FlR cls = .plain → RFreeAt C r (intLen C r - 3)) →
      (k.h3FlL cls = .twoTau (-265) → H3OneTwoTauL C r) →
      (k.h3FlR cls = .twoTau (-265) → 5 ≤ intLen C r ∧ H3OneTwoTauR C r (intLen C r - 5)) →
      V10CanonBody C r cid := fun cls n cid hc hD hT9 hsub hL hR hL2 hR2 =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨k, cls, n, hc, hfam, hD, hT9, hT, hsub, hL, hR, hL2, hR2⟩)))))))
  -- Split right-clean (`A5`, `Ant`) vs left-clean (`m5e`, `mnte`)
  have hRight : (k = .a5 ∨ k = .ant) →
      (∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) ∨
        SingleIntervalRefuted C r := by
    intro hk
    have hD3 : 3 ≤ intLen C r := by rcases hk with rfl | rfl <;> cases hfam <;> assumption
    have hcl : ∀ j, 1 ≤ j → j + 1 < intLen C r → CleanAt C r j := by
      rcases hk with rfl | rfl
      · cases hfam with
        | A5 _ c hc h5 htri =>
          intro j hj1 hj2
          refine ⟨h5.2 ⟨j, by omega⟩ (fun h => by have hv : j = c.val := congrArg Fin.val h; omega),
            htri.tri (by omega), htri.tri (by omega)⟩
      · cases hfam with
        | Ant _ e he hdeg4 hnt =>
          intro j hj1 hj2
          refine ⟨hdeg4 ⟨j, by omega⟩,
            hnt.2 ⟨j + 1, by omega⟩ (fun h => by have hv : j + 1 = e.val := congrArg Fin.val h; omega),
            hnt.2 ⟨j, by omega⟩ (fun h => by have hv : j = e.val := congrArg Fin.val h; omega)⟩
    have hRA : RightAnchorOK C r := by
      have h1 := hcl (intLen C r - 2) (by omega) (by omega)
      refine rightAnchorOK_iff_last.mpr ⟨?_, le_of_eq (by simpa [show intLen C r - 2 + 1 = intLen C r - 1 by omega] using h1.1)⟩
      simpa [show intLen C r - 2 + 1 = intLen C r - 1 by omega] using h1.2.1
    have hLA0 : k.la = 1 → LeftAnchorOK C r := by rcases hk with rfl | rfl <;> intro h <;> cases h
    have hlenOf : intLen C r = k.lenOf (intLen C r) := by rcases hk with rfl | rfl <;> rfl
    have hflL2 : ∀ fl, k.h2FlL fl = .none := by rcases hk with rfl | rfl <;> intro _ <;> rfl
    have hflL3 : ∀ cls, k.h3FlL cls = .none := by rcases hk with rfl | rfl <;> intro _ <;> rfl
    have hoff : k.subOff = 1 := by rcases hk with rfl | rfl <;> rfl
    have hsz_eq : k.subSz (intLen C r) = intLen C r - 3 := by rcases hk with rfl | rfl <;> rfl
    by_cases h3 : intLen C r = 3
    · by_cases hT9 : intTEff C r < ((900 : ℤ) : ℝ) * ddeg
      · have hsub2 : EndH2Matches C r k false (intLen C r) := ⟨fun _ => rfl, fun h4 => by omega⟩
        cases hc : endH2Canon k false (intLen C r) with
        | none => exact Or.inr (.endH2 k false (intLen C r) hfam hlenOf hT9 hflags hsub2 hc)
        | some cid =>
          obtain ⟨hm, hd⟩ := endH2Canon_meta hc
          have hflR : k.h2FlR false = .none := by rcases hk with rfl | rfl <;> rfl
          have hcert : V9Cert C r 0 (k.h2FlL false).tag (k.h2FlR false).tag 0 0 ∅ ∅ := by
            rw [hflL2, hflR]; dsimp only [V10FlankMeta.tag]
            simpa [expo_zero le_rfl] using defect1_h2_cert hfam hbase0 LFlankV9.none (RFlankV9.none 0) le_rfl
          exact Or.inl (realize_hasMeta_sem hm hcert hT hflags (hlenOf ▸ hd) hLA0 (fun _ => hRA)
            (hbodyH2 false _ cid hc hlenOf hT9 hsub2 (by rw [hflL2]; intro h; cases h) (by rw [hflR]; intro h; cases h)))
      · push Not at hT9
        cases hc : endH3SetCanon k (intLen C r) with
        | none =>
          exact Or.inr (.endH3 k .r0 (intLen C r) hfam hlenOf hT9 hT hflags (fun h4 => by omega)
            hc (by rcases hk with rfl | rfl <;> rw [h3] <;> decide))
        | some cid =>
          obtain ⟨hm, hd⟩ := endH3SetCanon_meta hc
          exact Or.inl (realize_hasMeta_sem hm (V9Cert.of_intTEff_ge 900 (by norm_num) hT9) hT hflags
            (hlenOf ▸ hd) hLA0 (fun _ => hRA) (hbodySet _ cid hc hlenOf hT9 (fun h4 => by omega)))
    · have hD4 : 4 ≤ intLen C r := by omega
      set sz := k.subSz (intLen C r)
      have hclW : ∀ j, j ≤ sz → CleanAt C r (k.subOff + j) := fun j hj => hcl (k.subOff + j) (by omega) (by omega)
      obtain ⟨ctx, hτ, hU⟩ := SubStripCtx.exists_ofCleanWin hT56 (off := k.subOff) (sz := sz) (by omega) hclW
      have hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg :=
        lt_of_le_of_lt (subStrip_subConc_le_cleanConc hclW hτ) hclean_lt
      have htot_le := ctx.sub_raw_total_le_one hsmall (by omega : sz - 1 < sz)
      set s := ctx.subRawState (sz - 1)
      have hRF_of : s.rightFree sz = true → RFreeAt C r (intLen C r - 3) := fun hrf => by
        have hst2 : ctx.subColState (sz - 1) = .st2 := by
          simp only [FrozenState.rightFree, Bool.and_eq_true] at hrf
          exact (ctx.subRawState_prev (sz - 1)).symm.trans (of_decide_eq_true hrf.1.2)
        have hc2 := (ctx.sub_colState_st2_iff hsmall (by omega : sz - 1 < sz)).mp hst2
        rw [hU ⟨sz - 1, by omega⟩] at hc2; dsimp only at hc2
        rw [show k.subOff + (sz - 1) + 1 = intLen C r - 3 + 1 by omega, v10Upper_succ] at hc2
        exact ⟨by omega, hcl (intLen C r - 3) (by omega) (by omega),
          by simpa only [show intLen C r - 3 + 1 = intLen C r - 2 by omega] using
            hcl (intLen C r - 2) (by omega) (by omega), by omega⟩
      by_cases ht0 : s.total = 0
      · by_cases hT9 : intTEff C r < ((900 : ℤ) : ℝ) * ddeg
        · by_cases hrf : s.rightFree sz = true
          · cases hc : endH2Canon k true (intLen C r) with
            | none =>
              exact Or.inr (.endH2 k true (intLen C r) hfam hlenOf hT9 hflags
                ⟨fun h3 => by omega, fun _ => ⟨ctx, ⟨hτ, hU⟩, ht0, by rcases hk with rfl | rfl <;> exact hrf.symm⟩⟩ hc)
            | some cid =>
              obtain ⟨hm, hd⟩ := endH2Canon_meta hc
              have hflR : k.h2FlR true = .plain := by rcases hk with rfl | rfl <;> rfl
              have hRF := hRF_of hrf
              have hcert : V9Cert C r 0 (k.h2FlL true).tag (k.h2FlR true).tag
                  (expo 0 0) (expo (intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2)) 0)
                  ∅ (apexUpper C r (intLen C r - 3)) := by
                rw [hflL2, hflR]; dsimp only [V10FlankMeta.tag]
                simpa [show intLen C r - 3 + 1 = intLen C r - 2 by omega] using
                  defect1_h2_cert hfam hbase0 LFlankV9.none (RFlankV9.free hRF) (Nat.zero_le _)
              exact Or.inl (realize_hasMeta_sem hm hcert hT hflags (hlenOf ▸ hd) hLA0 (fun _ => hRA)
                (hbodyH2 true _ cid hc hlenOf hT9
                  ⟨fun h3 => by omega, fun _ => ⟨ctx, ⟨hτ, hU⟩, ht0, by rcases hk with rfl | rfl <;> exact hrf.symm⟩⟩
                  (by rw [hflL2]; intro h; cases h) (fun _ => hRF)))
          · exact Or.inr (.endH2 k false (intLen C r) hfam hlenOf hT9 hflags
              ⟨fun h3 => by omega, fun _ => ⟨ctx, ⟨hτ, hU⟩, ht0,
                by rcases hk with rfl | rfl <;> exact (Bool.eq_false_iff.mpr hrf).symm⟩⟩
              (by rcases hk with rfl | rfl <;> unfold endH2Canon endH2Table v10Lookup <;> simp [show 3 ≠ intLen C r by omega]))
        · push Not at hT9
          cases hcs : endH3SetCanon k (intLen C r) with
          | some cid =>
            obtain ⟨hm, hd⟩ := endH3SetCanon_meta hcs
            exact Or.inl (realize_hasMeta_sem hm (V9Cert.of_intTEff_ge 900 (by norm_num) hT9) hT hflags
              (hlenOf ▸ hd) hLA0 (fun _ => hRA)
              (hbodySet _ cid hcs hlenOf hT9 fun _ => ⟨ctx, ⟨hτ, hU⟩, htot_le⟩))
          | none =>
            cases hc : endH3ClsCanon k .r0 (intLen C r) with
            | none =>
              exact Or.inr (.endH3 k .r0 (intLen C r) hfam hlenOf hT9 hT hflags
                (fun _ => ⟨ctx, ⟨hτ, hU⟩, Or.inl ht0⟩) hcs hc)
            | some cid =>
              obtain ⟨hm, hd⟩ := endH3ClsCanon_meta hc
              have hflR : k.h3FlR .r0 = .none := by rcases hk with rfl | rfl <;> rfl
              have hcert : V9Cert C r (-300) (k.h3FlL .r0).tag (k.h3FlR .r0).tag 0 0 ∅ ∅ := by
                rw [hflL3, hflR]; dsimp only [V10FlankMeta.tag]
                exact V9Cert.of_intTEff_ge 900 (by norm_num) hT9
              exact Or.inl (realize_hasMeta_sem hm hcert hT hflags (hlenOf ▸ hd) hLA0 (fun _ => hRA)
                (hbodyCls .r0 _ cid hc hlenOf hT9 (fun _ => ⟨ctx, ⟨hτ, hU⟩, Or.inl ht0⟩)
                  (by rw [hflL3]; intro h; cases h) (by rw [hflR]; intro h; cases h)
                  (by rw [hflL3]; intro h; cases h) (by rw [hflR]; intro h; cases h)))
      · have ht1 : s.total = 1 := by omega
        have hcred : IntCreditV9 C r (if s.leftFree sz then k.subOff + 2 else k.subOff)
            ((if s.rightFree sz then k.subOff + sz - 1 else k.subOff + sz + 1) -
              (if s.leftFree sz then k.subOff + 2 else k.subOff)) (300 * ddeg) :=
          subStrip_intCredit hclW hτ (by omega) hsmall ht1
        have hT9 : ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
          have hc1 := concCredit_le_cleanConc hcred.choose_spec.2
          have hge := family_intTEff_ge_cleanConc hfam
          rw [hbase0] at hge; push_cast at hge ⊢; linarith
        cases hcs : endH3SetCanon k (intLen C r) with
        | some cid =>
          obtain ⟨hm, hd⟩ := endH3SetCanon_meta hcs
          exact Or.inl (realize_hasMeta_sem hm (V9Cert.of_intTEff_ge 900 (by norm_num) hT9) hT hflags
            (hlenOf ▸ hd) hLA0 (fun _ => hRA)
            (hbodySet _ cid hcs hlenOf hT9 fun _ => ⟨ctx, ⟨hτ, hU⟩, htot_le⟩))
        | none =>
          by_cases hrf : s.rightFree sz = true
          · have hRF := hRF_of hrf
            by_cases hbf : ∃ k₀, k₀ + 1 < sz ∧ (ctx.subRawState k₀).total = 0 ∧
                (ctx.subRawState (k₀ + 1)).total = 1 ∧ ctx.SubIsPipe2Step k₀
            · cases hc : endH3ClsCanon k .free_bf (intLen C r) with
              | none =>
                exact Or.inr (.endH3 k .free_bf (intLen C r) hfam hlenOf hT9 hT hflags
                  (fun _ => ⟨ctx, ⟨hτ, hU⟩, ⟨ht1, by rcases hk with rfl | rfl <;> exact hrf, hbf⟩⟩) hcs hc)
              | some cid =>
                obtain ⟨k₀, hk₀, h0, h1, hp2⟩ := hbf
                obtain ⟨hm, hd⟩ := endH3ClsCanon_meta hc
                have hflR : k.h3FlR .free_bf = .plain := by rcases hk with rfl | rfl <;> rfl
                have hfp := subStrip_freePairAt hclW hU hsmall hp2
                have hage0 := (ctx.sub_pipe2_jump_age_eq hsmall (by omega) h0 hp2).2.1
                have hage_eq : s.age = min 3 (((sz - 1) - (k₀ + 1) : ℕ) : ℤ) :=
                  ctx.subRawState_age_from_zero hsmall (by omega) (by omega : sz - 1 < sz) h1 hage0
                have hage2 : 2 ≤ s.age := by
                  simp only [FrozenState.rightFree, Bool.and_eq_true, Bool.or_eq_true,
                    decide_eq_true_eq, ht1, one_ne_zero, false_or] at hrf; exact hrf.2
                have hcert : V9Cert C r (-335) (k.h3FlL .free_bf).tag (k.h3FlR .free_bf).tag
                    (expo 0 0) (expo (intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2)) 0)
                    ∅ (apexUpper C r (intLen C r - 3)) := by
                  rw [hflL3, hflR]; dsimp only [V10FlankMeta.tag]
                  simpa [show intLen C r - 3 + 1 = intLen C r - 2 by omega] using
                    defect1_h3_bf_cert hfam hbase0 LFlankV9.none (RFlankV9.free hRF) hfp
                      (by omega) (Nat.zero_le _) (by omega)
                exact Or.inl (realize_hasMeta_sem hm hcert hT hflags (hlenOf ▸ hd) hLA0 (fun _ => hRA)
                  (hbodyCls .free_bf _ cid hc hlenOf hT9
                    (fun _ => ⟨ctx, ⟨hτ, hU⟩, ⟨ht1, by rcases hk with rfl | rfl <;> exact hrf, ⟨k₀, hk₀, h0, h1, hp2⟩⟩⟩)
                    (by rw [hflL3]; intro h; cases h) (fun _ => hRF)
                    (by rw [hflL3]; intro h; cases h) (by rw [hflR]; intro h; cases h)))
            · cases hc : endH3ClsCanon k .free_1x (intLen C r) with
              | none =>
                exact Or.inr (.endH3 k .free_1x (intLen C r) hfam hlenOf hT9 hT hflags
                  (fun _ => ⟨ctx, ⟨hτ, hU⟩, ⟨ht1, by rcases hk with rfl | rfl <;> exact hrf, hbf⟩⟩) hcs hc)
              | some cid =>
                obtain ⟨hm, hd⟩ := endH3ClsCanon_meta hc
                have hflR : k.h3FlR .free_1x = .plain := by rcases hk with rfl | rfl <;> rfl
                have hlen_pos := IntCreditV9.length_pos hcred (by positivity)
                have hhi_eq : (if s.rightFree sz then k.subOff + sz - 1 else k.subOff + sz + 1) = intLen C r - 3 := by
                  rw [ite_eq_left hrf]; omega
                have hcert : V9Cert C r (-300) (k.h3FlL .free_1x).tag (k.h3FlR .free_1x).tag
                    (expo 0 0) (expo (intConc C r (intLen C r - 3) + intConc C r (intLen C r - 2)) 0)
                    ∅ (apexUpper C r (intLen C r - 3)) := by
                  rw [hflL3, hflR]; dsimp only [V10FlankMeta.tag]
                  simpa [show intLen C r - 3 + 1 = intLen C r - 2 by omega] using
                    v9Cert_plain hfam LFlankV9.none (RFlankV9.free hRF) hcred (Nat.zero_le _)
                      (by rw [hhi_eq] at hlen_pos ⊢; omega) (by rw [hbase0]; push_cast; linarith)
                exact Or.inl (realize_hasMeta_sem hm hcert hT hflags (hlenOf ▸ hd) hLA0 (fun _ => hRA)
                  (hbodyCls .free_1x _ cid hc hlenOf hT9
                    (fun _ => ⟨ctx, ⟨hτ, hU⟩, ⟨ht1, by rcases hk with rfl | rfl <;> exact hrf, hbf⟩⟩)
                    (by rw [hflL3]; intro h; cases h) (fun _ => hRF)
                    (by rw [hflL3]; intro h; cases h) (by rw [hflR]; intro h; cases h)))
          · by_cases hr12 : ∃ k₀, k₀ + 1 < sz ∧ (ctx.subRawState k₀).total = 0 ∧
                (ctx.subRawState (k₀ + 1)).total = 1 ∧ ctx.SubIsPipe2Step k₀ ∧
                s.age = 1 ∧ 2 ≤ sz ∧ ctx.subColState (sz - 1) = .st2
            · cases hc : endH3ClsCanon k .tau_bf (intLen C r) with
              | none =>
                exact Or.inr (.endH3 k .tau_bf (intLen C r) hfam hlenOf hT9 hT hflags
                  (fun _ => ⟨ctx, ⟨hτ, hU⟩, ⟨ht1, by rcases hk with rfl | rfl <;> exact Bool.eq_false_iff.mpr hrf,
                    by rcases hk with rfl | rfl <;> exact hr12⟩⟩) hcs hc)
              | some cid =>
                obtain ⟨k₀, hk₀, h0, h1, hp2, hage1, hsz2, hst2⟩ := hr12
                obtain ⟨hm, hd⟩ := endH3ClsCanon_meta hc
                have hflR : k.h3FlR .tau_bf = .twoTau (-265) := by rcases hk with rfl | rfl <;> rfl
                have hage0 := (ctx.sub_pipe2_jump_age_eq hsmall (by omega) h0 hp2).2.1
                have hage_eq : s.age = min 3 (((sz - 1) - (k₀ + 1) : ℕ) : ℤ) :=
                  ctx.subRawState_age_from_zero hsmall (by omega) (by omega : sz - 1 < sz) h1 hage0
                have hk0_eq : k.subOff + k₀ = intLen C r - 5 := by omega
                have hfp : FreePairAt C r (intLen C r - 5) :=
                  hk0_eq ▸ subStrip_freePairAt hclW hU hsmall hp2
                have hRF : RFreeAt C r (intLen C r - 5 + 2) := by
                  have hc2 := (ctx.sub_colState_st2_iff hsmall (by omega : sz - 1 < sz)).mp hst2
                  rw [hU ⟨sz - 1, by omega⟩] at hc2; dsimp only at hc2
                  rw [show k.subOff + (sz - 1) + 1 = intLen C r - 5 + 2 + 1 by omega, v10Upper_succ] at hc2
                  exact ⟨by omega, hcl (intLen C r - 5 + 2) (by omega) (by omega),
                    by simpa only [show intLen C r - 5 + 2 + 1 = intLen C r - 5 + 3 by omega] using
                      hcl (intLen C r - 5 + 3) (by omega) (by omega), by omega⟩
                have htau : H3OneTwoTauR C r (intLen C r - 5) := R1TauAt.h3OneTwoTauR ⟨hfp, hRF⟩
                have hcert : V9Cert C r (-335) (k.h3FlL .tau_bf).tag (k.h3FlR .tau_bf).tag
                    (expo 0 0) (expo (intConc C r (intLen C r - 5) + intConc C r (intLen C r - 5 + 1) +
                      intConc C r (intLen C r - 5 + 2) + intConc C r (intLen C r - 5 + 3)) 335)
                    ∅ (apexUpper C r (intLen C r - 5 + 2)) := by
                  rw [hflL3, hflR]; norm_num [V10FlankMeta.tag]
                  exact defect1_h3_R12tau_cert hfam hbase0 LFlankV9.none htau le_rfl (Nat.zero_le _)
                exact Or.inl (realize_hasMeta_sem hm hcert hT hflags (hlenOf ▸ hd) hLA0 (fun _ => hRA)
                  (hbodyCls .tau_bf _ cid hc hlenOf hT9
                    (fun _ => ⟨ctx, ⟨hτ, hU⟩, ⟨ht1, by rcases hk with rfl | rfl <;> exact Bool.eq_false_iff.mpr hrf,
                      by rcases hk with rfl | rfl <;> exact ⟨k₀, hk₀, h0, h1, hp2, hage1, hsz2, hst2⟩⟩⟩)
                    (by rw [hflL3]; intro h; cases h) (by rw [hflR]; intro h; cases h)
                    (by rw [hflL3]; intro h; cases h) (fun _ => ⟨by omega, htau⟩)))
            · cases hc : endH3ClsCanon k .r0 (intLen C r) with
              | none =>
                exact Or.inr (.endH3 k .r0 (intLen C r) hfam hlenOf hT9 hT hflags
                  (fun _ => ⟨ctx, ⟨hτ, hU⟩, Or.inr ⟨ht1, by rcases hk with rfl | rfl <;> exact Bool.eq_false_iff.mpr hrf,
                    by rcases hk with rfl | rfl <;> exact hr12⟩⟩) hcs hc)
              | some cid =>
                obtain ⟨hm, hd⟩ := endH3ClsCanon_meta hc
                have hflR : k.h3FlR .r0 = .none := by rcases hk with rfl | rfl <;> rfl
                have hcert : V9Cert C r (-300) (k.h3FlL .r0).tag (k.h3FlR .r0).tag 0 0 ∅ ∅ := by
                  rw [hflL3, hflR]; dsimp only [V10FlankMeta.tag]
                  exact V9Cert.of_intTEff_ge 900 (by norm_num) hT9
                exact Or.inl (realize_hasMeta_sem hm hcert hT hflags (hlenOf ▸ hd) hLA0 (fun _ => hRA)
                  (hbodyCls .r0 _ cid hc hlenOf hT9
                    (fun _ => ⟨ctx, ⟨hτ, hU⟩, Or.inr ⟨ht1, by rcases hk with rfl | rfl <;> exact Bool.eq_false_iff.mpr hrf,
                      by rcases hk with rfl | rfl <;> exact hr12⟩⟩)
                    (by rw [hflL3]; intro h; cases h) (by rw [hflR]; intro h; cases h)
                    (by rw [hflL3]; intro h; cases h) (by rw [hflR]; intro h; cases h)))
  have hLeft : (k = .m5e ∨ k = .mnte) →
      (∃ q : V10ClassRecord, V10RealizedRecord C r q ∧ NodeSemanticsV10 C r q.cls.nodeId) ∨
        SingleIntervalRefuted C r := by
    intro hk
    have hD3 : 3 ≤ intLen C r := by rcases hk with rfl | rfl <;> cases hfam <;> assumption
    have hcl : ∀ j, j < intLen C r - 2 → CleanAt C r j := by
      rcases hk with rfl | rfl
      · cases hfam with
        | m5e _ c hc h5 htri =>
          intro j hj
          refine ⟨h5.2 ⟨j, by omega⟩ (fun h => by have hv : j = c.val := congrArg Fin.val h; omega),
            htri.tri (by omega), htri.tri (by omega)⟩
      · cases hfam with
        | mnte _ e he hdeg4 hnt =>
          intro j hj
          refine ⟨hdeg4 ⟨j, by omega⟩,
            hnt.2 ⟨j + 1, by omega⟩ (fun h => by have hv : j + 1 = e.val := congrArg Fin.val h; omega),
            hnt.2 ⟨j, by omega⟩ (fun h => by have hv : j = e.val := congrArg Fin.val h; omega)⟩
    have hLA : LeftAnchorOK C r := by
      have h0 := hcl 0 (by omega)
      exact leftAnchorOK_iff_first.mpr ⟨h0.2.2, le_of_eq h0.1⟩
    have hRA0 : k.ra = 1 → RightAnchorOK C r := by rcases hk with rfl | rfl <;> intro h <;> cases h
    set L4 := intLen C r - 2
    have hlenOf : intLen C r = k.lenOf L4 := by rcases hk with rfl | rfl <;> change _ = L4 + 2 <;> omega
    have hflR2 : ∀ fl, k.h2FlR fl = .none := by rcases hk with rfl | rfl <;> intro _ <;> rfl
    have hflR3 : ∀ cls, k.h3FlR cls = .none := by rcases hk with rfl | rfl <;> intro _ <;> rfl
    have hoff : k.subOff = 0 := by rcases hk with rfl | rfl <;> rfl
    have hsz_eq : k.subSz L4 = L4 - 1 := by rcases hk with rfl | rfl <;> rfl
    by_cases hL1 : L4 = 1
    · by_cases hT9 : intTEff C r < ((900 : ℤ) : ℝ) * ddeg
      · have hsub2 : EndH2Matches C r k false L4 := ⟨fun _ => rfl, fun h4 => by omega⟩
        cases hc : endH2Canon k false L4 with
        | none => exact Or.inr (.endH2 k false L4 hfam hlenOf hT9 hflags hsub2 hc)
        | some cid =>
          obtain ⟨hm, hd⟩ := endH2Canon_meta hc
          have hflL : k.h2FlL false = .none := by rcases hk with rfl | rfl <;> rfl
          have hcert : V9Cert C r 0 (k.h2FlL false).tag (k.h2FlR false).tag 0 0 ∅ ∅ := by
            rw [hflL, hflR2]; dsimp only [V10FlankMeta.tag]
            simpa [expo_zero le_rfl] using defect1_h2_cert hfam hbase0 LFlankV9.none (RFlankV9.none 0) le_rfl
          exact Or.inl (realize_hasMeta_sem hm hcert hT hflags (hlenOf ▸ hd) (fun _ => hLA) hRA0
            (hbodyH2 false _ cid hc hlenOf hT9 hsub2 (by rw [hflL]; intro h; cases h) (by rw [hflR2]; intro h; cases h)))
      · push Not at hT9
        cases hc : endH3SetCanon k L4 with
        | none =>
          exact Or.inr (.endH3 k .r0 L4 hfam hlenOf hT9 hT hflags (fun h4 => by omega)
            hc (by rcases hk with rfl | rfl <;> rw [hL1] <;> decide))
        | some cid =>
          obtain ⟨hm, hd⟩ := endH3SetCanon_meta hc
          exact Or.inl (realize_hasMeta_sem hm (V9Cert.of_intTEff_ge 900 (by norm_num) hT9) hT hflags
            (hlenOf ▸ hd) (fun _ => hLA) hRA0 (hbodySet _ cid hc hlenOf hT9 (fun h4 => by omega)))
    · have hL2 : 2 ≤ L4 := by omega
      set sz := k.subSz L4
      have hclW : ∀ j, j ≤ sz → CleanAt C r (k.subOff + j) := fun j hj => by
        rw [hoff, Nat.zero_add]; exact hcl j (by omega)
      obtain ⟨ctx, hτ, hU⟩ := SubStripCtx.exists_ofCleanWin hT56 (off := k.subOff) (sz := sz) (by omega) hclW
      have hsmall : ctx.subConc 0 (sz + 1) < 600 * ddeg :=
        lt_of_le_of_lt (subStrip_subConc_le_cleanConc hclW hτ) hclean_lt
      have htot_le := ctx.sub_raw_total_le_one hsmall (by omega : sz - 1 < sz)
      set s := ctx.subRawState (sz - 1)
      have hLF_of : s.leftFree sz = true → LFreeAt C r := fun hlf => by
        have hnb : (ctx.subRawState 0).leftBusy = false :=
          ctx.subRawState_leftBusy_mono hsmall (n₂ := sz - 1) (Nat.zero_le _) (by omega)
            (by simp only [FrozenState.leftFree, Bool.and_eq_true, Bool.not_eq_true'] at hlf; exact hlf.2)
        have hst2 : ctx.subColState 0 = .st2 := by simpa [SubStripCtx.subRawState, frozenInit] using hnb
        have hc2 := (ctx.sub_colState_st2_iff hsmall (by omega : 0 < sz)).mp hst2
        rw [hU ⟨0, by omega⟩] at hc2; dsimp only at hc2
        rw [hoff, Nat.zero_add, v10Upper_succ] at hc2
        exact ⟨hcl 0 (by omega), hcl 1 (by omega), by omega⟩
      by_cases ht0 : s.total = 0
      · by_cases hT9 : intTEff C r < ((900 : ℤ) : ℝ) * ddeg
        · by_cases hlf : s.leftFree sz = true
          · cases hc : endH2Canon k true L4 with
            | none =>
              exact Or.inr (.endH2 k true L4 hfam hlenOf hT9 hflags
                ⟨fun h3 => by omega, fun _ => ⟨ctx, ⟨hτ, hU⟩, ht0, by rcases hk with rfl | rfl <;> exact hlf.symm⟩⟩ hc)
            | some cid =>
              obtain ⟨hm, hd⟩ := endH2Canon_meta hc
              have hflL : k.h2FlL true = .plain := by rcases hk with rfl | rfl <;> rfl
              have hLF := hLF_of hlf
              have hcert : V9Cert C r 0 (k.h2FlL true).tag (k.h2FlR true).tag
                  (expo (intConc C r 0 + intConc C r 1) 0) (expo 0 0) (apexUpper C r 0) ∅ := by
                rw [hflL, hflR2]; dsimp only [V10FlankMeta.tag]
                exact defect1_h2_cert hfam hbase0 (LFlankV9.free hLF) (RFlankV9.none 2) le_rfl
              exact Or.inl (realize_hasMeta_sem hm hcert hT hflags (hlenOf ▸ hd) (fun _ => hLA) hRA0
                (hbodyH2 true _ cid hc hlenOf hT9
                  ⟨fun h3 => by omega, fun _ => ⟨ctx, ⟨hτ, hU⟩, ht0, by rcases hk with rfl | rfl <;> exact hlf.symm⟩⟩
                  (fun _ => hLF) (by rw [hflR2]; intro h; cases h)))
          · exact Or.inr (.endH2 k false L4 hfam hlenOf hT9 hflags
              ⟨fun h3 => by omega, fun _ => ⟨ctx, ⟨hτ, hU⟩, ht0,
                by rcases hk with rfl | rfl <;> exact (Bool.eq_false_iff.mpr hlf).symm⟩⟩
              (by rcases hk with rfl | rfl <;> unfold endH2Canon endH2Table v10Lookup <;> simp [show 1 ≠ L4 by omega]))
        · push Not at hT9
          cases hcs : endH3SetCanon k L4 with
          | some cid =>
            obtain ⟨hm, hd⟩ := endH3SetCanon_meta hcs
            exact Or.inl (realize_hasMeta_sem hm (V9Cert.of_intTEff_ge 900 (by norm_num) hT9) hT hflags
              (hlenOf ▸ hd) (fun _ => hLA) hRA0
              (hbodySet _ cid hcs hlenOf hT9 fun _ => ⟨ctx, ⟨hτ, hU⟩, htot_le⟩))
          | none =>
            cases hc : endH3ClsCanon k .r0 L4 with
            | none =>
              exact Or.inr (.endH3 k .r0 L4 hfam hlenOf hT9 hT hflags
                (fun _ => ⟨ctx, ⟨hτ, hU⟩, Or.inl ht0⟩) hcs hc)
            | some cid =>
              obtain ⟨hm, hd⟩ := endH3ClsCanon_meta hc
              have hflL : k.h3FlL .r0 = .none := by rcases hk with rfl | rfl <;> rfl
              have hcert : V9Cert C r (-300) (k.h3FlL .r0).tag (k.h3FlR .r0).tag 0 0 ∅ ∅ := by
                rw [hflL, hflR3]; dsimp only [V10FlankMeta.tag]
                exact V9Cert.of_intTEff_ge 900 (by norm_num) hT9
              exact Or.inl (realize_hasMeta_sem hm hcert hT hflags (hlenOf ▸ hd) (fun _ => hLA) hRA0
                (hbodyCls .r0 _ cid hc hlenOf hT9 (fun _ => ⟨ctx, ⟨hτ, hU⟩, Or.inl ht0⟩)
                  (by rw [hflL]; intro h; cases h) (by rw [hflR3]; intro h; cases h)
                  (by rw [hflL]; intro h; cases h) (by rw [hflR3]; intro h; cases h)))
      · have ht1 : s.total = 1 := by omega
        have hcred : IntCreditV9 C r (if s.leftFree sz then k.subOff + 2 else k.subOff)
            ((if s.rightFree sz then k.subOff + sz - 1 else k.subOff + sz + 1) -
              (if s.leftFree sz then k.subOff + 2 else k.subOff)) (300 * ddeg) :=
          subStrip_intCredit hclW hτ (by omega) hsmall ht1
        have hT9 : ((900 : ℤ) : ℝ) * ddeg ≤ intTEff C r := by
          have hc1 := concCredit_le_cleanConc hcred.choose_spec.2
          have hge := family_intTEff_ge_cleanConc hfam
          rw [hbase0] at hge; push_cast at hge ⊢; linarith
        cases hcs : endH3SetCanon k L4 with
        | some cid =>
          obtain ⟨hm, hd⟩ := endH3SetCanon_meta hcs
          exact Or.inl (realize_hasMeta_sem hm (V9Cert.of_intTEff_ge 900 (by norm_num) hT9) hT hflags
            (hlenOf ▸ hd) (fun _ => hLA) hRA0
            (hbodySet _ cid hcs hlenOf hT9 fun _ => ⟨ctx, ⟨hτ, hU⟩, htot_le⟩))
        | none =>
          by_cases hlf : s.leftFree sz = true
          · have hLF := hLF_of hlf
            by_cases hbf : ∃ k₀, k₀ + 1 < sz ∧ (ctx.subRawState k₀).total = 0 ∧
                (ctx.subRawState (k₀ + 1)).total = 1 ∧ ctx.SubIsPipe2Step k₀
            · cases hc : endH3ClsCanon k .free_bf L4 with
              | none =>
                exact Or.inr (.endH3 k .free_bf L4 hfam hlenOf hT9 hT hflags
                  (fun _ => ⟨ctx, ⟨hτ, hU⟩, ⟨ht1, by rcases hk with rfl | rfl <;> exact hlf, hbf⟩⟩) hcs hc)
              | some cid =>
                obtain ⟨k₀, hk₀, h0, h1, hp2⟩ := hbf
                obtain ⟨hm, hd⟩ := endH3ClsCanon_meta hc
                have hflL : k.h3FlL .free_bf = .plain := by rcases hk with rfl | rfl <;> rfl
                have hfp : FreePairAt C r k₀ := by
                  simpa only [hoff, Nat.zero_add] using subStrip_freePairAt hclW hU hsmall hp2
                have hnb : (ctx.subRawState (k₀ + 1)).leftBusy = false :=
                  ctx.subRawState_leftBusy_mono hsmall (n₂ := sz - 1) (by omega) (by omega)
                    (by simp only [FrozenState.leftFree, Bool.and_eq_true, Bool.not_eq_true'] at hlf; exact hlf.2)
                have hk0_ge2 : 2 ≤ k₀ := by
                  by_contra hlt
                  have hbr := ctx.subRawBranch_spec hsmall (by omega : k₀ + 1 < sz)
                  have hp2p : (ctx.subRawState k₀).prev = .st2 := (ctx.subRawState_prev k₀).trans hp2.2.1
                  have he0 := frozenEntry_two_zero (ctx.subRawState k₀) (k₀ + 2) (ctx.subRawState_oneXValid k₀) (Or.inl hp2p)
                  have hnm : (ctx.subRouteAt k₀).budget = .absent := by
                    simp only [SubStripCtx.subRouteAt, dite_eq_left (by omega : k₀ + 1 < sz), hp2.2.2.2, ite_false]
                  have hb := hbr.1; unfold frozenBranches at hb; dsimp only at hb
                  simp only [hp2p, hp2.2.2.1, and_self, reduceCtorEq, ite_false, ite_true, he0,
                    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
                  rcases hb with hEq | hEq | hEq
                  · have := congrArg V10Route.budget hbr.2.1; change (ctx.subRawBranch k₀).budget = _ at this; rw [hEq, hnm] at this; cases this
                  · change (ctx.subRawBranch k₀).busy = false at hnb
                    rw [hEq] at hnb; simp [show k₀ + 2 < 4 by omega] at hnb
                  · have := congrArg V10Route.budget hbr.2.1; change (ctx.subRawBranch k₀).budget = _ at this; rw [hEq, hnm] at this; cases this
                have hcert : V9Cert C r (-335) (k.h3FlL .free_bf).tag (k.h3FlR .free_bf).tag
                    (expo (intConc C r 0 + intConc C r 1) 0) (expo 0 0) (apexUpper C r 0) ∅ := by
                  rw [hflL, hflR3]; dsimp only [V10FlankMeta.tag]
                  exact defect1_h3_bf_cert hfam hbase0 (LFlankV9.free hLF) (RFlankV9.none (intLen C r - 1))
                    hfp (by omega) hk0_ge2 (by omega)
                exact Or.inl (realize_hasMeta_sem hm hcert hT hflags (hlenOf ▸ hd) (fun _ => hLA) hRA0
                  (hbodyCls .free_bf _ cid hc hlenOf hT9
                    (fun _ => ⟨ctx, ⟨hτ, hU⟩, ⟨ht1, by rcases hk with rfl | rfl <;> exact hlf, ⟨k₀, hk₀, h0, h1, hp2⟩⟩⟩)
                    (fun _ => hLF) (by rw [hflR3]; intro h; cases h)
                    (by rw [hflL]; intro h; cases h) (by rw [hflR3]; intro h; cases h)))
            · cases hc : endH3ClsCanon k .free_1x L4 with
              | none =>
                exact Or.inr (.endH3 k .free_1x L4 hfam hlenOf hT9 hT hflags
                  (fun _ => ⟨ctx, ⟨hτ, hU⟩, ⟨ht1, by rcases hk with rfl | rfl <;> exact hlf, hbf⟩⟩) hcs hc)
              | some cid =>
                obtain ⟨hm, hd⟩ := endH3ClsCanon_meta hc
                have hflL : k.h3FlL .free_1x = .plain := by rcases hk with rfl | rfl <;> rfl
                have hlen_pos := IntCreditV9.length_pos hcred (by positivity)
                have hlo_eq : (if s.leftFree sz then k.subOff + 2 else k.subOff) = 2 := by
                  rw [ite_eq_left hlf, hoff]
                have hcert : V9Cert C r (-300) (k.h3FlL .free_1x).tag (k.h3FlR .free_1x).tag
                    (expo (intConc C r 0 + intConc C r 1) 0) (expo 0 0) (apexUpper C r 0) ∅ := by
                  rw [hflL, hflR3]; dsimp only [V10FlankMeta.tag]
                  exact v9Cert_plain hfam (LFlankV9.free hLF) (RFlankV9.none (intLen C r - 1)) hcred
                    (by rw [hlo_eq]) (by rw [hlo_eq] at hlen_pos ⊢; split_ifs at hlen_pos ⊢ <;> omega)
                    (by rw [hbase0]; push_cast; linarith)
                exact Or.inl (realize_hasMeta_sem hm hcert hT hflags (hlenOf ▸ hd) (fun _ => hLA) hRA0
                  (hbodyCls .free_1x _ cid hc hlenOf hT9
                    (fun _ => ⟨ctx, ⟨hτ, hU⟩, ⟨ht1, by rcases hk with rfl | rfl <;> exact hlf, hbf⟩⟩)
                    (fun _ => hLF) (by rw [hflR3]; intro h; cases h)
                    (by rw [hflL]; intro h; cases h) (by rw [hflR3]; intro h; cases h)))
          · by_cases hl12 : ∃ k₀, k₀ + 1 < sz ∧ (ctx.subRawState k₀).total = 0 ∧
                (ctx.subRawState (k₀ + 1)).total = 1 ∧ ctx.SubIsPipe2Step k₀ ∧
                k₀ = 1 ∧ 3 ≤ sz ∧ ctx.subColState 0 = .st2
            · cases hc : endH3ClsCanon k .tau_bf L4 with
              | none =>
                exact Or.inr (.endH3 k .tau_bf L4 hfam hlenOf hT9 hT hflags
                  (fun _ => ⟨ctx, ⟨hτ, hU⟩, ⟨ht1, by rcases hk with rfl | rfl <;> exact Bool.eq_false_iff.mpr hlf,
                    by rcases hk with rfl | rfl <;> exact hl12⟩⟩) hcs hc)
              | some cid =>
                obtain ⟨k₀, hk₀, h0, h1, hp2, hk01, hsz3, hst2⟩ := hl12
                obtain ⟨hm, hd⟩ := endH3ClsCanon_meta hc
                have hflL : k.h3FlL .tau_bf = .twoTau (-265) := by rcases hk with rfl | rfl <;> rfl
                have hfp : FreePairAt C r 1 := by
                  simpa only [hoff, hk01, Nat.zero_add] using subStrip_freePairAt hclW hU hsmall hp2
                have hLF : LFreeAt C r := by
                  have hc2 := (ctx.sub_colState_st2_iff hsmall (by omega : 0 < sz)).mp hst2
                  rw [hU ⟨0, by omega⟩] at hc2; dsimp only at hc2
                  rw [hoff, Nat.zero_add, v10Upper_succ] at hc2
                  exact ⟨hcl 0 (by omega), hcl 1 (by omega), by omega⟩
                have htau : H3OneTwoTauL C r := L1TauAt.h3OneTwoTauL ⟨hLF, hfp⟩
                have hcert : V9Cert C r (-335) (k.h3FlL .tau_bf).tag (k.h3FlR .tau_bf).tag
                    (expo (intConc C r 0 + intConc C r 1 + intConc C r 2 + intConc C r 3) 335)
                    (expo 0 0) (apexUpper C r 0) ∅ := by
                  rw [hflL, hflR3]; norm_num [V10FlankMeta.tag]
                  exact defect1_h3_L12tau_cert hfam hbase0 htau (RFlankV9.none (intLen C r - 1)) le_rfl (by omega)
                exact Or.inl (realize_hasMeta_sem hm hcert hT hflags (hlenOf ▸ hd) (fun _ => hLA) hRA0
                  (hbodyCls .tau_bf _ cid hc hlenOf hT9
                    (fun _ => ⟨ctx, ⟨hτ, hU⟩, ⟨ht1, by rcases hk with rfl | rfl <;> exact Bool.eq_false_iff.mpr hlf,
                      by rcases hk with rfl | rfl <;> exact ⟨k₀, hk₀, h0, h1, hp2, hk01, hsz3, hst2⟩⟩⟩)
                    (by rw [hflL]; intro h; cases h) (by rw [hflR3]; intro h; cases h)
                    (fun _ => htau) (by rw [hflR3]; intro h; cases h)))
            · cases hc : endH3ClsCanon k .r0 L4 with
              | none =>
                exact Or.inr (.endH3 k .r0 L4 hfam hlenOf hT9 hT hflags
                  (fun _ => ⟨ctx, ⟨hτ, hU⟩, Or.inr ⟨ht1, by rcases hk with rfl | rfl <;> exact Bool.eq_false_iff.mpr hlf,
                    by rcases hk with rfl | rfl <;> exact hl12⟩⟩) hcs hc)
              | some cid =>
                obtain ⟨hm, hd⟩ := endH3ClsCanon_meta hc
                have hflL : k.h3FlL .r0 = .none := by rcases hk with rfl | rfl <;> rfl
                have hcert : V9Cert C r (-300) (k.h3FlL .r0).tag (k.h3FlR .r0).tag 0 0 ∅ ∅ := by
                  rw [hflL, hflR3]; dsimp only [V10FlankMeta.tag]
                  exact V9Cert.of_intTEff_ge 900 (by norm_num) hT9
                exact Or.inl (realize_hasMeta_sem hm hcert hT hflags (hlenOf ▸ hd) (fun _ => hLA) hRA0
                  (hbodyCls .r0 _ cid hc hlenOf hT9
                    (fun _ => ⟨ctx, ⟨hτ, hU⟩, Or.inr ⟨ht1, by rcases hk with rfl | rfl <;> exact Bool.eq_false_iff.mpr hlf,
                      by rcases hk with rfl | rfl <;> exact hl12⟩⟩)
                    (by rw [hflL]; intro h; cases h) (by rw [hflR3]; intro h; cases h)
                    (by rw [hflL]; intro h; cases h) (by rw [hflR3]; intro h; cases h)))
  cases k
  · exact hRight (Or.inl rfl)
  · exact hRight (Or.inr rfl)
  · exact hLeft (Or.inl rfl)
  · exact hLeft (Or.inr rfl)

#print axioms bdFirstIn_prev_frame
#print axioms m1_left_frame_gen
#print axioms m1_left_fake_apex
#print axioms cornerUpperL_gen_sector
#print axioms m1_right_frame_gen
#print axioms m1_right_fake_apex
#print axioms cornerUpperR_gen_sector
#print axioms m1_next_index
#print axioms m1_actual_neighbors
#print axioms m1_actual_geometry
#print axioms bdIntNb_eq_firstOut
#print axioms m1_actualA_eq_apex
#print axioms m1_actualB_eq_apex
#print axioms m1_none_side_bound
#print axioms m1_allocate_dichotomy
#print axioms m1_allocate_inactive
#print axioms m1_allocate_left_free
#print axioms m1_allocate_left_oneTau
#print axioms m1_allocate_left_lawA
#print axioms m1_allocate_right_free
#print axioms m1_allocate_right_oneTau
#print axioms m1_allocate_right_lawA
#print axioms M1SideAllocation.rawLo
#print axioms M1SideAllocation.rawHi
#print axioms m1_allocate_low
#print axioms m1_allocate_high
#print axioms effectiveLast_ne_right
#print axioms effectiveColumn_single
#print axioms effectiveLast_st2_iff
#print axioms effectiveLast_st3_iff
#print axioms effectiveLast_compatible
#print axioms effectiveLast_entry
#print axioms effectiveLast_branches
#print axioms effectiveLast_counters
#print axioms effectiveLast_total
#print axioms effectiveLast_flanks
#print axioms effectiveLast_transition
#print axioms v10_assignment_of_classified_records
#print axioms v10_records_no_adj_M1
#print axioms legalEdge_of_v10_records
#print axioms v10ExpectedMeta_edgeCoherent
#print axioms v10ExpectedEdge_of_classes
#print axioms V10RecordAgrees.specAgrees
#print axioms v10AssignmentOfRecords_spec
#print axioms ruleWindowGeom_of_v10_records
#print axioms h1_r0_absorbs_lr
#print axioms h1_r0_away_from_seven
#print axioms cleanStrip_family
#print axioms c7H1Record_classOK
#print axioms c7H1Record_bin
#print axioms c7H1R0_classification
#print axioms c7H1Record_agrees
#print axioms v10ExpectedRows_length
#print axioms v10ExpectedMeta_bounds
#print axioms v10ExpectedMeta_dMin_corrections
#print axioms v10ExpectedMeta_c7_canon
#print axioms v10ExpectedMeta_flank_split
#print axioms st2_of_two_le_upper_of_hReal_le_one
#print axioms left_free_st2_of_hReal_le_one
#print axioms right_free_st2_of_hReal_le_one
#print axioms classV9OK_relabel
#print axioms flankSplitRecord_classOK
#print axioms flankBinOK_505
#print axioms flankBinOK_509
#print axioms flankSplitRecord_low
#print axioms flankSplitRecord_high
#print axioms flankSplitRecord_bin
#print axioms flankSplitRecord_node_lt
#print axioms st3_le_hReal
#print axioms no_st3_of_hReal_le_one
#print axioms left_flank_exact
#print axioms right_flank_exact
#print axioms emV9_one_overlap
#print axioms emSeqV9_one_overlap

#print axioms cornerUpperL_mem_X_gen
#print axioms cornerUpperR_mem_X_gen
#print axioms cornerUpperL_left_extreme_gen
#print axioms m1_left_free_bounds_gen
#print axioms m1_left_oneTau_bounds_gen
#print axioms cornerUpperR_right_extreme_gen
#print axioms m1_right_free_bounds_gen
#print axioms m1_right_oneTau_bounds_gen
#print axioms m1_left_ext_bounds_gen
#print axioms m1_right_ext_bounds_gen
#print axioms m1_left_ext_sideBound_gen
#print axioms m1_right_ext_sideBound_gen
#print axioms cornerUpperL_three_ge_600_gen
#print axioms cornerUpperR_three_ge_600_gen

#print axioms m1_left_free_dichotomy_gen
#print axioms m1_left_oneTau_dichotomy_gen
#print axioms m1_right_free_dichotomy_gen
#print axioms m1_right_oneTau_dichotomy_gen
#print axioms m1_left_lawA_dichotomy_gen
#print axioms m1_right_lawA_dichotomy_gen
#print axioms m1BrokenL_ext_le_one_gen
#print axioms m1BrokenR_ext_le_one_gen

#print axioms m1_angle_dichotomy_gen
#print axioms m1_lo_cap_credits_gen
#print axioms m1_hi_cap_credits_gen

#print axioms m1BrokenAt_ext_le_one
#print axioms m1_left_ext_dichotomy_gen
#print axioms m1_right_ext_dichotomy_gen

#print axioms m1_left_ext_phase_gen
#print axioms m1_right_ext_phase_gen

#print axioms m1_left_tau_ext_dichotomy_gen
#print axioms m1_right_tau_ext_dichotomy_gen

#print axioms m1_allocate_left_of_flank
#print axioms m1_allocate_right_of_flank

#print axioms m1ClassRecord_agrees
#print axioms m1ClassRecord_bin
#print axioms m1BandGeom_ok
#print axioms m1ClassRecord_classOK

#print axioms exists_m1_class_record

#print axioms v10ExpectedMeta_m1_and_reserves
#print axioms V10RealizedRecord.isM1Edge
#print axioms V10RealizedRecord.flank_m1
#print axioms V10RealizedRecord.reserves
#print axioms m1_neighbors_nonM1
#print axioms m1RawSupply_of_recordSupplies
#print axioms exists_v10_two_pass

#print axioms emV9_two_reservation
#print axioms exists_v10_outerAssignment_of_nonM1

#print axioms frozenBranch_age_cases
#print axioms frozenEntry_age_lower
#print axioms frozenEntry_age_step
#print axioms frozenBranch_age_lower
#print axioms frozenBranch_age_step
#print axioms frozenBranch_busy_mono
#print axioms v10RawState_age_lower
#print axioms v10RawState_oneX_companion

#print axioms frozenBranch_age_first
#print axioms frozenBranch_first_defect

#print axioms v10_first_defect_support
#print axioms v10_h1_support

#print axioms v10_h1_interior_credit

#print axioms v10RawState_leftBusy_initial
#print axioms v10RawState_leftFree_flank
#print axioms v10RawState_rightFree_flank
#print axioms IntCreditV9.length_pos
#print axioms v10_h1_flank_room
#print axioms h1_control_cert

#print axioms intLen_ne_two
#print axioms realize_of_canon
#print axioms realize_bigCW_sink
#print axioms realize_s4_both_tri_sink
#print axioms realize_s4_Ltri_sink
#print axioms realize_s4_Rtri_sink
#print axioms realize_triD1
#print axioms cleanH0Canon_meta
#print axioms cleanH1Canon_meta
#print axioms ch2ACanon_meta
#print axioms ch2BCanon_meta
#print axioms endH2Canon_meta
#print axioms endH3SetCanon_meta
#print axioms endH3ClsCanon_meta
#print axioms doubleEndCanon_meta
#print axioms m5iCanon_meta
#print axioms mntiCanon_meta
#print axioms s3HiCanon_meta
#print axioms realize_of_hasMeta
#print axioms v10_raw_interior_credit
#print axioms s3_hi_L1tau_half_cert
#print axioms s3_hi_R1tau_half_cert
#print axioms s3_hi_LR1tau_half_cert
#print axioms mnti_gaps_le_conc
#print axioms mnti_merged_right_sep
#print axioms local_merged_geom
#print axioms SubStripCtx.sub_raw_credit
#print axioms SubStripCtx.sub_exists_defect_jump
#print axioms SubStripCtx.sub_pipe2_jump_age_eq
#print axioms SubStripCtx.SubIsPipe2Step.half_conc
#print axioms SubStripCtx.exists_ofCleanWin
#print axioms SubStripCtx.subRawState_age_from_zero
#print axioms subStrip_intCredit
#print axioms subStrip_freePairAt
#print axioms subStrip_subConc_le_cleanConc
#print axioms m5i_subConc_sum_eq
#print axioms mnti_subConc_sum_le
#print axioms corner_s3_hi_r1tau_cert
#print axioms isTwoBangStep_intCredit
#print axioms v10_lift_flags
#print axioms nodeSem_of_realized_canon
#print axioms realize_hasMeta_sem
#print axioms classify_doubleEnd
#print axioms classify_end

end Erdos1066.Lower19_72.OuterClassifyGeom
