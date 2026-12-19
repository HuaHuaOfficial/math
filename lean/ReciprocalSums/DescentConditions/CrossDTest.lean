import ReciprocalSums.DescentConditions.CrossDLine
import ReciprocalSums.WeilPairing.Exception

/-! On the split multiplicative target, the three tests are entirely
in the second slot. In particular 5 is NOT assumed to occur in the first. -/
noncomputable section
namespace ReciprocalSums.CrossDyad
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Selmer ReciprocalSums.WeilPairing.Descent Filter
open scoped Classical Topology

local notation "F" => ℚ_[2]
variable {m:F} (hm:m≠0) (hl:m≠1)
open ReciprocalSums.WeilPairing.Dyadic
open ReciprocalSums.Diophantine.Cover ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.HilbertSymbols
set_option autoImplicit false
set_option maxHeartbeats 840000
variable {n:ℕ} {c:ZOne m} {P:Geom m}

theorem Stiff.checks (h₀:Stiff m) {x y:F} (hx:x≠0) (hy:y≠0)
    (hx₅:H x 5≠1) (hx₁:H x (-1)≠1) (hx₂:H x 2≠1) : Cover m x y := by
  obtain ⟨i,j,hij⟩ := even_class hx (h_even hx₅)
  have he:i=false := by
    cases i
    · rfl
    exact False.elim (hx₁ ((class_left hx (signed_ne true j) hij (-1)).trans (h_neg j)))
  subst i
  have hj:j=false := by
    cases j
    · rfl
    apply False.elim
    apply hx₂
    refine (class_left hx (signed_ne false true) hij 2).trans ?_
    change H (5:F) 2=1
    rw [ReciprocalSums.HilbertSymbols.symm 5,h_five]
    apply ord_odd
    rw [show (2:F).valuation=1 by
      simpa only [Nat.cast_ofNat] using (Padic.valuation_p (p:=2))]
    exact odd_one
  subst j
  obtain ⟨i,j,k,hij'⟩ := priced hy
  exact rescale one_ne_zero (price_ne i j k) hx hy
    (by rw [←inv_div]; exact hij.inv) (by rw [←inv_div];exact hij'.inv) (h₀.full i j k)

theorem first_level (h₀:Stiff m) {c:ZOne m} (hc:Killed 1 c)
    (h:Orthogonal hm hl 1 c) :
    ∃P:Geom m,ReciprocalSums.Selmer.boundary m P=c:=by
  have e:c+c=0:=by
    apply Subtype.ext
    funext g
    change c.val g+c.val g=0
    simpa only [pow_one,two_smul] using hc g
  obtain ⟨⟨χ,ψ⟩,rfl⟩:=signZ_recover hm hl c e
  obtain ⟨x,hx⟩:=character_surjective χ
  obtain ⟨y,hy⟩:=character_surjective ψ
  have hf:(5:F)≠0:=by norm_num
  have h₁:H x 5≠1:=left_force hm hl hx hf (h₀.full false false true) h
  have h₂:H x (-1)≠1:=left_force hm hl hx (by simp) (h₀.full false true false) h
  have h₃:H x 2≠1:=left_force hm hl hx (by norm_num) (by
    simpa [price, ReciprocalSums.DescentCohomology.LocalTwo.signed, ReciprocalSums.DescentCohomology.LocalTwo.pos]
      using h₀.full true false false) h
  have hs := h₀.checks hx.ne hy.ne h₁ h₂ h₃
  obtain ⟨P,hP⟩:=(cover_iff_trivial hm hl hx hy).mp hs
  refine ⟨P,Subtype.ext (funext fun g=>?_)⟩
  change act m g P-P=geomTor hm hl (χ g) (ψ g)
  rw [hP,add_sub_cancel_left]

/-- Full implication on every level; no assumption on the size of the
local cohomology group or existence of its duality pairing. -/
theorem all_levels (h₀:Stiff m) (hc:Killed n c) (h:Orthogonal hm hl n c) :
    ∃P:Geom m,ReciprocalSums.Selmer.boundary m P=c:=by
  induction n generalizing c with
  | zero=>
    have e:=killed_iff.mp hc
    rw [pow_zero,one_smul] at e
    exact ⟨0,by rw [map_zero,e]⟩
  | succ n ih=>
    have h₁:Killed 1 (((2:ℕ)^n) • c):=by
      rw [killed_iff,pow_one,←mul_smul,←pow_succ']
      exact killed_iff.mp hc
    obtain ⟨P,hP⟩:=first_level hm hl h₀ h₁ (bottom_test hm hl hc h)
    obtain ⟨Q,hQ⟩:=divide hm hl P n
    have e:((2:ℕ)^n) • ReciprocalSums.Selmer.boundary m Q=((2:ℕ)^n) • c:=by
      rw [←map_nsmul,hQ,hP]
    have hd:Killed n (c-ReciprocalSums.Selmer.boundary m Q):=by
      rw [killed_iff,smul_sub,e,sub_self]
    have hq:Stable (n+1) Q:=by
      rw [stable_iff,killed_iff,pow_succ',mul_smul,e,←mul_smul,←pow_succ']
      exact killed_iff.mp hc
    obtain ⟨R,hR⟩:=ih hd (trim_test hm hl hd (subtract_kummer hm hl hc h hq))
    exact ⟨R+Q,by rw [map_add,hR,sub_add_cancel]⟩

/-- One test point with logarithm bounded below. The loss j+3 does not
depend on the level n or the choice of the division point P. -/
theorem single_test (h₀:Stiff m) {L:Points m→+F} (hL:Matches L)
    (hc:Killed n c) {U:Points m} {j:ℕ} (hj:(1/2:ℝ)^j≤‖L U‖)
    (he:((2:ℕ)^n) • P=base m U) (ht:Tested hm hl n c P) :
    ∃R:Geom m,ReciprocalSums.Selmer.boundary m R=((2:ℕ)^(j+3)) • c:=by
  have hp:Stable n P:=by intro g;rw [he,act_base]
  let d:ℕ:=2^(j+3)
  have hd:Killed n (d • c):=by
    rw [killed_iff,smul_comm,killed_iff.mp hc,smul_zero]
  apply all_levels hm hl h₀ hd
  intro Q hq
  obtain ⟨V,hV⟩:=(act_fixed (((2:ℕ)^n) • Q)).mp hq
  obtain ⟨k,T,hT⟩:=ReciprocalSums.CrossDyad.index_bound hm hl h₀ hL hj V n
  apply pull_test hm hl hc hq d
  apply congruent_test hm hl hc hp ht k T
  rw [smul_comm ((2:ℕ)^n) d,smul_comm ((2:ℕ)^n) k,he,←hV]
  let f:Points m→+Geom m:=pointHom (ι F) rfl
  change d • f V=k • f U+((2:ℕ)^n) • f T
  rw [←map_nsmul,←map_nsmul,←map_nsmul,←map_add]
  exact congrArg f hT

end ReciprocalSums.CrossDyad
