import ReceiverCMRigid
import Mathlib.Algebra.Polynomial.Splits

/-! RR21a. The prime-index cusp branches in characteristic two.
Their sum is the square-of-index branch of the *same* reduced J,
rather than just a rational function with undetermined coefficients. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace DotsCurve.Center.Receiver.CM.QSeries.Spoke
open Polynomial
open scoped Classical
local notation "k" => ZMod 2
local notation "S" => PowerSeries (ZMod 2)
local notation "C₂" => AlgebraicClosure (ZMod 2)
local notation "T" => PowerSeries (AlgebraicClosure (ZMod 2))
variable {r : ℕ}

def emb : S →+* T := PowerSeries.map (algebraMap k C₂)

theorem emb_inj : Function.Injective emb :=
  PowerSeries.map_injective _ (algebraMap k C₂).injective

def rot (ζ : C₂) (i : ℕ) : S →+* T :=
  (PowerSeries.rescale (ζ^i)).comp emb

theorem rotate (ζ : C₂) (i n : ℕ) (X : S) :
    PowerSeries.coeff n (rot ζ i X) =
      (ζ^n)^i * algebraMap k C₂ (PowerSeries.coeff n X) := by
  rw [rot,RingHom.comp_apply,PowerSeries.coeff_rescale,emb,PowerSeries.coeff_map,
    ←pow_mul,mul_comm i n,pow_mul]

theorem at_lead : PowerSeries.coeff 1 reducedJ = 1 := by
  rw [reducedJ,at_two,ite_eq_left (by decide),odd_sigma _ (by decide),
    ite_eq_left (show IsSquare (1:ℕ) from ⟨1,rfl⟩)]

theorem different {ζ : C₂} (hζ : IsPrimitiveRoot ζ r) :
    Set.InjOn (fun i : ℕ => rot ζ i reducedJ) (Finset.range r) := by
  intro i hi j hj h
  apply hζ.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  simpa only [rotate,at_lead,pow_one,map_one,mul_one] using
    congrArg (PowerSeries.coeff 1) h

theorem fixed {ζ : C₂} (hζ : IsPrimitiveRoot ζ r) (hr : r ≠ 0) (i : ℕ) :
    rot ζ i (col r) = emb (col r) := by
  apply PowerSeries.ext
  intro n
  rw [rotate,emb,PowerSeries.coeff_map]
  by_cases h : r∣n
  · rw [(hζ.pow_eq_one_iff_dvd n).mpr h,one_pow,one_mul]
  rw [col,dite_eq_left hr,PowerSeries.coeff_expand,ite_eq_right h,map_zero,mul_zero]

theorem drop_sq (hr : Nat.Prime r) (ho : Odd r) (n : ℕ) :
    PowerSeries.coeff n (col (r^2)) =
      if r∣n then PowerSeries.coeff n reducedJ else 0 := by
  have hr' := pow_ne_zero 2 hr.ne_zero
  rw [col,dite_eq_left hr',PowerSeries.coeff_expand]
  by_cases hd : r^2∣n
  · obtain ⟨a,rfl⟩ := hd
    have hv : r ∣ r^2*a := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
    rw [ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hr'),
      ite_eq_left hv,reducedJ,at_two,at_two]
    have he : Odd (r^2*a) ↔ Odd a := by rw [Nat.odd_mul,sq,Nat.odd_mul];simp [ho]
    by_cases ha : Odd a
    · rw [ite_eq_left ha,ite_eq_left (he.mpr ha),odd_sigma _ ha,
        odd_sigma _ (he.mpr ha)]
      simp only [sq_drop hr]
    rw [ite_eq_right ha,ite_eq_right (mt he.mp ha)]
  rw [ite_eq_right hd]
  by_cases hu : r ∣ n
  · rw [ite_eq_left hu,reducedJ,at_two]
    by_cases hn : Odd n
    · rw [ite_eq_left hn,odd_sigma _ hn,ite_eq_right (fun h => hd (square_in hr h hu))]
    rw [ite_eq_right hn]
  rw [ite_eq_right hu]

theorem alias_sum (hr : Nat.Prime r) (ho : Odd r) {ζ : C₂} (hζ : IsPrimitiveRoot ζ r) :
    (∑ i ∈ Finset.range r, rot ζ i reducedJ) = emb (col (r^2)) := by
  apply PowerSeries.ext
  intro n
  simp only [map_sum,rotate,←Finset.sum_mul,emb,PowerSeries.coeff_map,drop_sq hr ho]
  by_cases h : r ∣ n
  · have hc : (r:C₂)=1 := by
      simpa only [map_natCast,map_one] using congrArg (algebraMap k C₂)
        (ZMod.natCast_eq_one_iff_odd.mpr ho)
    rw [ite_eq_left h,(hζ.pow_eq_one_iff_dvd n).mpr h]
    simp [hc]
  have he := (hζ.pow_of_coprime n (hr.coprime_iff_not_dvd.mpr h).symm).geom_sum_eq_zero
    hr.one_lt
  rw [ite_eq_right h,map_zero,he,zero_mul]

theorem vieta {p : T[X]} (hp : p≠0) (hd : p.natDegree ≤ r)
    (hr : Nat.Prime r) (ho : Odd r) {ζ : C₂} (hζ : IsPrimitiveRoot ζ r)
    (hv : ∀ i : ℕ, p.eval (rot ζ i reducedJ) = 0) :
    p.natDegree=r ∧ p.nextCoeff= -p.leadingCoeff * emb (col (r^2)) := by
  let w := fun i : ℕ => rot ζ i reducedJ
  let J := (Finset.range r).image w
  have hc : J.card=r := (Finset.card_image_of_injOn (different hζ)).trans (Finset.card_range _)
  have hl : J.val ≤ p.roots := by
    apply (Multiset.le_iff_subset J.nodup).mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show x∈J from hx)
    exact (mem_roots hp).mpr (hv i)
  have he : J.val=p.roots :=
    Multiset.eq_of_le_of_card_le hl ((Polynomial.card_roots' p).trans (hd.trans hc.ge))
  have hcard : p.roots.card=r := (congrArg Multiset.card he.symm).trans hc
  have hn := le_antisymm hd (hcard ▸ Polynomial.card_roots' p)
  have hs := (splits_iff_card_roots.mpr (hcard.trans hn.symm)).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  have hsum : J.val.sum=emb (col (r^2)) := by
    rw [←show (∑ x ∈ J,x)=J.val.sum by change (J.val.map id).sum=J.val.sum; rw [Multiset.map_id]]
    rw [show J=(Finset.range r).image w from rfl,Finset.sum_image (different hζ)]
    exact alias_sum hr ho hζ
  exact ⟨hn,hs.trans (congrArg (fun z : T => -p.leadingCoeff*z) ((congrArg Multiset.sum he.symm).trans hsum))⟩

#print axioms different
#print axioms fixed
#print axioms alias_sum
#print axioms vieta
end DotsCurve.Center.Receiver.CM.QSeries.Spoke