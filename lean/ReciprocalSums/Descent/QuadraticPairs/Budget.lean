import ReciprocalSums.LocalOperators.Capital
import ReciprocalSums.Descent.QuadraticPairs.Lens

/-! For a fixed finite free ring, one fixed exponent controls every
precision of every representative of the signal. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.DescentCohomology.Pass Module Filter Finset
open scoped Classical
local notation "O" => ℤ_[2]
variable {V:Type} [CommRing V] [Algebra O V] [Module.Free O V] [Module.Finite O V]
  {J:Type} [Fintype J]

lemma drop_scale {e d:ℕ} {x:V} (h:(2:V)^e∣(2:V)^d*x) : (2:V)^(e-d)∣x:=by
  by_cases hd:d≤e
  · obtain ⟨w,hw⟩:=h
    refine ⟨w,smul_right_injective V (pow_ne_zero d (two_ne_zero : (2:O)≠0)) ?_⟩
    simp only [Algebra.smul_def,map_pow,map_ofNat]
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hd,hw]
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge hd),pow_zero]
  exact one_dvd _

lemma image_one (b:Basis J O V): imageRank (1:V)=Fintype.card J:=by
  have hr:LinearMap.range (Algebra.lmul O V (1:V))=⊤:=by
    rw [LinearMap.range_eq_top]
    exact fun x=>⟨x,one_mul x⟩
  rw [imageRank,hr,finrank_top,finrank_eq_card_basis b]

theorem stepped (z:V) (d:ℕ) :
    ∃c:ℕ,∀e:ℕ,∃U:Finset V,2^((e-c)*imageRank z)≤U.card ∧
      ∀w:V,(2:V)^e∣w-z→∀x∈U,∀y∈U,(2:V)^e∣(x-y)*((2:V)^d*w)→x=y:=by
  obtain ⟨c,hc⟩:=capacity z
  refine ⟨d+c,fun e=>?_⟩
  obtain ⟨U,hu,h⟩:=hc (e-d)
  refine ⟨U,by rw [←Nat.sub_sub];exact hu,?_⟩
  intro w hw x hx y hy hd
  have hw': (2:V)^(e-d) ∣ w-z:=dvd_trans (pow_dvd_pow _ (Nat.sub_le _ _)) hw
  apply h x hx y hy w hw'
  apply drop_scale (d:=d)
  rwa [mul_left_comm ((2:V)^d)]

theorem budget (M:Dial J V) (z:V) (n:ℕ) :
    ∃c w:ℕ,∀e:ℕ,∃U W:Finset V,
      2^((e-c)*Fintype.card J)≤U.card ∧ 2^((e-w)*imageRank z)≤W.card ∧
      (∀x∈U,∀y∈U,(2:V)^e∣(x-y)*(2:V)^(2*(n+2)+3)→x=y) ∧
      ∀v:V,(2:V)^e∣v-z→∀x∈W,∀y∈W,(2:V)^e∣(x-y)*((2:V)^(2*(n+2))*(4*v))→x=y:=by
  obtain ⟨c,hc⟩:=stepped (1:V) (2*(n+2)+3)
  obtain ⟨w,hw⟩:=stepped z (2*(n+2)+2)
  refine ⟨c,w,fun e=>?_⟩
  obtain ⟨U,hu,hu'⟩:=hc e
  obtain ⟨W,hv,hv'⟩:=hw e
  rw [image_one M.b] at hu
  refine ⟨U,W,hu,hv,?_,?_⟩
  · simpa only [mul_one] using hu' 1 (by rw [sub_self];exact dvd_zero _)
  intro v hh x hx y hy hd
  apply hv' v hh x hx y hy
  convert hd using 1
  ring

end ReciprocalSums.EllipticCurves.Tower.Binary.Duo
end
