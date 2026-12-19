import ReciprocalSums.Arithmetic.Quadratic
import ReciprocalSums.Arithmetic.TwistedNorm

/-!
# The quadratic algebra from the two geometric embeddings

Interpolation uses both roots of m, so it works for nonsplit and split
places with the same statement.
-/
noncomputable section
namespace ReciprocalSums.SelmerCompanions
open ReciprocalSums.Selmer (Ω Γ ι)
open ReciprocalSums.Arithmetic.Twisted

variable {k : Type} [Field k] [CharZero k] {m u v U V a c : k} {r : Ω k}

def evalPair (u v : k) (r : Ω k) := ι k u + ι k v * (1+r)

theorem eval_act (u v : k) (r : Ω k) (σ : Γ k) :
    σ (evalPair u v r)=evalPair u v (σ r) := by
  rw [evalPair,evalPair,map_add,map_mul,map_add,map_one,σ.commutes,σ.commutes]

omit [CharZero k] in
theorem neg_root {r : Ω k} (hr : r^2=ι k m) : (-r)^2=ι k m := (neg_sq r).trans hr
omit [CharZero k] in
theorem act_root (hr : r^2=ι k m) (σ : Γ k) : (σ r)^2=ι k m := by
  rw [←map_pow,hr,σ.commutes]

theorem eval_norm (u v : k) (hr : r^2=ι k m) :
    ι k (quadNorm (1-m) u v) = evalPair u v r*evalPair u v (-r) := by
  simp only [evalPair,quadNorm,map_add,map_sub,map_pow,map_mul,map_ofNat,map_one,←hr]
  ring

theorem eval_mul (hr : r^2=ι k m) (u v U V : k) :
    evalPair (u*U-(1-m)*v*V) (u*V+v*U+2*v*V) r=evalPair u v r * evalPair U V r := by
  simp only [evalPair,map_add,map_sub,map_mul,map_ofNat,map_one,←hr]
  ring

theorem eval_square (hr : r^2=ι k m) (u v a c : k) :
    evalPair (sqU (1-m) u v a c) (sqV (1-m) u v a c) r=
      evalPair u v r * (evalPair a c r)^2 := by
  simp only [evalPair,sqU,sqV,map_add,map_sub,map_pow,map_mul,map_ofNat,map_one,←hr]
  ring

theorem eval_injective (hm : m≠0)
    (h : ∀ r : Ω k, r^2=ι k m → evalPair u v r=evalPair U V r) : u=U ∧ v=V := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (ι k m) (show 0<2 by decide)
  have hn : r≠0 := fun he => hm ((ι k).injective (by rw [←hr,he,map_zero];ring))
  have hp := h r hr
  have hq := h (-r) (neg_root hr)
  unfold evalPair at hp hq
  have hv : ι k v=ι k V := by
    apply mul_right_cancel₀ hn
    linear_combination (hp-hq)/2
  exact ⟨(ι k).injective (by rw [hv] at hp;exact add_right_cancel hp),(ι k).injective hv⟩

theorem interpolate (hm : m≠0) (F : Ω k → Ω k)
    (h : ∀ r : Ω k, r^2=ι k m → ∀ σ : Γ k, σ (F r)=F (σ r)) :
    ∃ u v : k, ∀ r : Ω k, r^2=ι k m → evalPair u v r=F r := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (ι k m) (show 0<2 by decide)
  have hn : r≠0 := fun he => hm ((ι k).injective (by rw [←hr,he,map_zero];ring))
  let A := (F r+F (-r))/2
  let B := (F r-F (-r))/(2*r)
  have he (σ : Γ k) : σ r=r ∨ σ r= -r :=
    sq_eq_sq_iff_eq_or_eq_neg.mp ((act_root hr σ).trans hr.symm)
  have ha (σ : Γ k) : σ A=A := by
    unfold A
    rw [map_div₀,map_add,map_ofNat,h _ hr,h _ (neg_root hr),map_neg]
    rcases he σ with ht|ht
    · rw [ht]
    rw [ht,neg_neg,add_comm]
  have hb (σ : Γ k) : σ B=B := by
    unfold B
    rw [map_div₀,map_sub,map_mul,map_ofNat,h _ hr,h _ (neg_root hr),map_neg]
    rcases he σ with ht|ht
    · rw [ht]
    rw [ht,neg_neg,mul_neg,←neg_sub (F r) (F (-r)),neg_div_neg_eq]
  obtain ⟨a,ha'⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=k) A).mpr ha
  obtain ⟨b,hb'⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=k) B).mpr hb
  refine ⟨a-b,b,fun s hs => ?_⟩
  rw [evalPair,map_sub,show ι k a=A from ha',show ι k b=B from hb']
  unfold A B
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans hr.symm) with ht|ht <;>
    rw [ht] <;> field_simp <;> ring

end ReciprocalSums.SelmerCompanions
