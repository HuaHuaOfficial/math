import ReciprocalSums.DescentConditions.CrossDTest
import ReciprocalSums.Descent.LocalRate

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.Bank.FiniteRow ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram
open ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator ReciprocalSums.Frobenius
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver Tube
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Clock ReciprocalSums.WeilPairing.Dyadic
open ReciprocalSums.WeilPairing.Descent (Split)
open Finset Filter
open scoped Classical Topology

local notation "k" => ℚ_[2]
local notation "G" => Γ ℚ_[2]
section
local notation "F" => ℚ_[2]
variable {m:F} (hm:m≠0) (hl:m≠1)
variable {t s:Γ F→ℕ} {e n:ℕ} {C D:Row m}
theorem node_single (hc:Ready ⊤ t (n+1) e C) (hd:Ready ⊤ s (n+1) e D)
    (hz:∀g i,0 < i → i ≤ n → C g i=0) (hs:Split ⊤ (2^e) (mix hm hl s (n+1) e C D))
    (h4:Stiff m) {L:Points m→+F} (hL:Matches L)
    {U:Points m} {j:ℕ} (hj:(1/2:ℝ)^j≤‖L U‖)
    {P:Geom m} (he:((2:ℕ)^e) • P=base m U) (hP:∀g,D g n=act m g P-P) :
    ∃ R:Geom m,∀g,((2:ℕ)^(j+3)) • C g 0=act m g R-R:=by
  obtain ⟨x,hx,hk⟩:=low_cycle hc hz
  have ht:ReciprocalSums.WeilPairing.Dyadic.Tested hm hl e x P:=by
    have eq:mix hm hl s (n+1) e C D=
        (fun g f=>pairing hm hl e (x.val g) (act m g (act m f P-P))):=by
      funext g f
      rw [low_mix hm hl hd hz,hx,hP]
    rw [eq] at hs
    exact hs
  obtain ⟨R,hR⟩:=single_test hm hl h4 hL hk hj he ht
  refine ⟨R,fun g=>?_⟩
  rw [←hx]
  exact (congrFun (congrArg Subtype.val hR) g).symm

end
variable {m:k} {n b e h:ℕ} {t:G→ℕ}

theorem node_labels (hm:m≠0) (hl:m≠1) (h4:Stiff m)
    {I:Type} (x:I→ZOne m) (hx:∀i,Killed e (x i)) :
    ∃φ:I→Fin (2^e),∀i j,φ i=φ j→
      ∃R:Geom m, ReciprocalSums.Selmer.boundary m R=(4:ℕ) • (x i-x j):=by
  obtain ⟨U,hU⟩:=Stiff.exists_odd hm hl h4
  obtain ⟨l,hl'⟩:=Stiff.line_integral hm hl h4 hU
  let X:=geometric_half hm hl
  let P:=Receiver.CM.AxisPair.Integral.halves X (base m U) e
  have he:((2:ℕ)^e) • P=base m U:=Receiver.CM.AxisPair.Integral.many X _ e
  have hp:ReciprocalSums.WeilPairing.Dyadic.Stable e P:=by intro g;rw [he,act_base]
  obtain ⟨φ,hφ⟩:=fixed_labels hm hl Binary.Local.two_labels x hx hp
  refine ⟨φ,fun i j h=>?_⟩
  have hc:Killed e (x i-x j):=by rw [killed_iff,smul_sub,killed_iff.mp (hx i),killed_iff.mp (hx j),sub_self]
  have hd:Killed e ((4:ℕ) • (x i-x j)):=by
    rw [killed_iff,smul_comm,killed_iff.mp hc,smul_zero]
  apply all_levels hm hl h4 hd
  intro Q hq
  obtain ⟨V,hV⟩:=(act_fixed (((2:ℕ)^e) • Q)).mp hq
  let a:=l (linePoint hm hl V)
  have ha:linePoint hm hl V=a • linePoint hm hl U:=by
    apply l.injective
    rw [map_smul,hl',smul_eq_mul,mul_one]
  obtain ⟨T,hT⟩:=ReciprocalSums.CrossDyad.line_saturation hm hl h4 ha e
  apply pull_test hm hl hc hq (4:ℕ)
  apply congruent_test hm hl hc hp (hφ i j h) (4*a.appr e) T
  rw [smul_comm ((2:ℕ)^e) (4:ℕ),smul_comm ((2:ℕ)^e) (4*a.appr e),he,←hV]
  let f:Points m→+Geom m:=pointHom (ι k) rfl
  change (4:ℕ) • f V=(4*a.appr e) • f U+((2:ℕ)^e) • f T
  rw [←map_nsmul,←map_nsmul,←map_nsmul,←map_add]
  exact congrArg f hT

theorem node_mark_top (hm:m≠0) (hl:m≠1) (h4:Stiff m)
    {ι:Type} (X:ι→Row m) (hx:∀i,Ready ⊤ t (n+1) e (X i)) :
    ∃φ:ι→Fin (2^e),∀i j,φ i=φ j→
      ∃R:Geom m,∀g,(4:ℕ) • ((X i-X j) g n)=act m g R-R:=by
  have ht (i:ι) : ∃x:ZOne m, (∀g,x.val g=X i g n) ∧ Killed e x:=by
    obtain ⟨x,hx,hk⟩:=low_cycle (moved_ready (hx i) n)
        (fun g j hj _=>(hx i).support g trivial |>.tail (j+n) (by omega))
    refine ⟨x,fun g=>?_,hk⟩
    rw [hx]
    change X i g (0+n)=X i g n
    rw [zero_add]
  choose x he hk using ht
  obtain ⟨φ,hφ⟩:=node_labels hm hl h4 x hk
  refine ⟨φ,fun i j hij=>?_⟩
  obtain ⟨R,hR⟩:=hφ i j hij
  refine ⟨R,fun g=>?_⟩
  rw [Pi.sub_apply,Pi.sub_apply,←he i g,←he j g]
  exact (congrFun (congrArg Subtype.val hR) g).symm


end ReciprocalSums.CrossDyad.Node
end
