import ReciprocalSums.QuadraticOrders.OrderEmbedding
import ReciprocalSums.Diophantine.Parity

/-!
# Evaluation at a specified odd split place

Hensel lifting of the integral coordinate ω matches the prescribed
residue map on the entire order. Passing to fractions constructs the
actual local embedding of the quadratic number field.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open Polynomial ReciprocalSums.Diophantine.Parity ReciprocalSums.QuadraticOrders
variable {r d : ℕ} [hr : Fact r.Prime]

theorem lift_coordinate {c : ℤ} {t : ZMod r}
    (ht : t^2=t-(c:ZMod r)) (hn : 2*t-1≠0) :
    ∃ z : ℤ_[r], z^2=z-(c:ℤ_[r]) ∧ PadicInt.toZMod z=t := by
  let s : ℤ_[r] := t.val
  have hs : PadicInt.toZMod s=t := by unfold s;rw [map_natCast,ZMod.natCast_zmod_val]
  have hu : ‖2*s-1‖=1 := (Sq.mod_unit _).mp (by rw [map_sub,map_mul,map_ofNat,map_one,hs];exact hn)
  have hv : ‖s^2-s+(c:ℤ_[r])‖<1 := (Sq.mod_zero _).mp (by
    rw [map_add,map_sub,map_intCast,map_pow,hs,ht];ring)
  let k : ℤ_[r] := c
  let F : Polynomial ℤ_[r] := X^2-X+C k
  have hu' : ‖aeval s (derivative F)‖=1 := by
    simpa [F,derivative_X_pow,one_add_one_eq_two] using hu
  have hh : ‖aeval s F‖ < ‖aeval s (derivative F)‖^2 := by
    rw [hu',one_pow]
    simpa [F,k] using hv
  obtain ⟨z,hz,hz',_⟩ := hensels_lemma hh
  have hz₀ : z^2-z+(c:ℤ_[r])=0 := by simpa [F,k] using hz
  rw [hu',←Sq.mod_zero,map_sub,hs,sub_eq_zero] at hz'
  exact ⟨z,by linear_combination hz₀,hz'⟩

variable {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] {δ ω : A}

theorem lift_order (hd : d.Prime) (hm : d%4=3) (hδ : δ^2=-(d:A)) (hw : 2*ω=1+δ)
    (hne : r≠d) (f : A →+* ZMod r) :
    ∃ g : A →+* ℤ_[r], Function.Injective g ∧ ∀ x, PadicInt.toZMod (g x)=f x := by
  obtain ⟨c,hc⟩ : ∃ c : ℤ, (d:ℤ)+1=4*c := ⟨((d:ℤ)+1)/4,by omega⟩
  have ht := congrArg f (omega_eq hδ hw hc)
  rw [map_pow,map_sub,map_intCast] at ht
  have h₀ : f δ≠0 := by
    intro he
    have hz := congrArg f hδ
    rw [map_pow,map_neg,map_natCast,he,zero_pow (by decide : 2≠0)] at hz
    have hz' : (d:ZMod r)=0 := neg_eq_zero.mp hz.symm
    exact hne ((Nat.prime_dvd_prime_iff_eq hr.out hd).mp ((ZMod.natCast_eq_zero_iff d r).mp hz'))
  have hs : 2*f ω-1≠0 := by
    have he := congrArg f hw
    rw [map_mul,map_add,map_ofNat,map_one] at he
    rw [he,add_sub_cancel_left]
    exact h₀
  obtain ⟨z,hz,hzw⟩ := lift_coordinate ht hs
  obtain ⟨g,hg⟩ := evaluation hd hδ hw hc hz
  refine ⟨g,eval_injective hd hδ g,?_⟩
  intro x
  obtain ⟨a,b,rfl⟩ := omega_coords hd hδ hw x
  rw [map_add,map_mul,map_intCast,map_intCast,hg,map_add,map_mul,map_intCast,map_intCast,hzw,
    map_add,map_mul,map_intCast,map_intCast]

end ReciprocalSums.TameSymbols
