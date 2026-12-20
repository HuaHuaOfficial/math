import ReciprocalSums.SelmerCompanions.JInterpolation
import ReciprocalSums.SelmerCompanions.JEigen
import ReciprocalSums.SelmerCompanions.JSigns
import ReciprocalSums.Arithmetic.Quartic

/-!
# The actual cohomological representative in the quadratic algebra

A moving square root implements the Galois action on both geometric
coordinates. This identifies a class without selecting independent
local square roots at split primes.
-/
noncomputable section
namespace ReciprocalSums.SelmerCompanions
open ReciprocalSums.Selmer (Ω Γ ι sign sign_sq sign_ne)
open ReciprocalSums.Arithmetic.Twisted
variable {k : Type} [Field k] {m D u v U V : k} {f g : ZOne m D}

def Realizes (f : ZOne m D) (u v : k) : Prop :=
  ∃ z : Ω k → Ω k, ∀ r : Ω k, r^2=ι k m →
    z r≠0 ∧ (z r)^2=evalPair u v r ∧
    ∀ σ : Γ k, σ (z r)=sign (Ω k) (wt f r σ)*z (σ r)

theorem realizes_zero (m D : k) : Realizes (0 : ZOne m D) 1 0 := by
  refine ⟨fun _ => 1,fun r _ => ⟨one_ne_zero,by simp [evalPair],fun σ => ?_⟩⟩
  have h : wt (0 : ZOne m D) r σ=1 := rfl
  simp [h]

variable [CharZero k]

theorem realizes_exists (hm : m≠0) (hl : m≠1) (hd : D≠0)
    (hmS : ¬IsSquare m) (hf : f+f=0) : ∃ u v : k, Realizes f u v := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (ι k m) (show 0<2 by decide)
  obtain ⟨τ,hτ⟩ := ReciprocalSums.Selmer.quadratic_flip hmS hr
  obtain ⟨z,hz⟩ := moving_eigen r (wt f) (wt_near_one f r) (wt_mul hm hl hd hr hf)
  have ht (s : Ω k) (hs : s^2=ι k m) : z s≠0 ∧ ∀ σ : Γ k,
      σ (z s)=sign (Ω k) (wt f s σ)*z (σ s) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans hr.symm) with he|he
    · rw [he];exact hz 1
    rw [he,←hτ];exact hz τ
  obtain ⟨u,v,hu⟩ := interpolate hm (fun s => (z s)^2) (by
    intro s hs σ
    rw [map_pow,(ht s hs).2 σ,mul_pow,sign_sq,one_mul])
  exact ⟨u,v,z,fun s hs => ⟨(ht s hs).1,(hu s hs).symm,(ht s hs).2⟩⟩

theorem Realizes.norm_ne (h : Realizes f u v) : quadNorm (1-m) u v≠0 := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (ι k m) (show 0<2 by decide)
  obtain ⟨z,hz⟩ := h
  intro he
  have ha := eval_norm u v hr
  rw [he,map_zero,←(hz r hr).2.1,←(hz _ (neg_root hr)).2.1] at ha
  exact mul_ne_zero (pow_ne_zero 2 (hz r hr).1) (pow_ne_zero 2 (hz _ (neg_root hr)).1) ha.symm

theorem Realizes.add (hm : m≠0) (hl : m≠1) (hd : D≠0)
    (hf : f+f=0) (hg : g+g=0) (h : Realizes f u v) (h' : Realizes g U V) :
    Realizes (f+g) (u*U-(1-m)*v*V) (u*V+v*U+2*v*V) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨w,hw⟩ := h'
  refine ⟨fun r => z r*w r,fun r hr => ⟨mul_ne_zero (hz r hr).1 (hw r hr).1,?_,?_⟩⟩
  · rw [eval_mul hr,mul_pow,(hz r hr).2.1,(hw r hr).2.1]
  intro σ
  rw [map_mul,(hz r hr).2.2 σ,(hw r hr).2.2 σ,wt_add hm hl hd hr hf hg,ReciprocalSums.Selmer.sign_mul]
  ring

theorem Realizes.scale (h : Realizes f u v) (hs : Scaled (1-m) u v U V)
    (hn : quadNorm (1-m) U V≠0) : Realizes f U V := by
  obtain ⟨a,c,rfl,rfl⟩ := hs
  obtain ⟨z,hz⟩ := h
  rw [sq_norm] at hn
  have hn' := (mul_ne_zero_iff.mp hn).2
  refine ⟨fun r => z r*evalPair a c r,fun r hr => ⟨?_,?_,?_⟩⟩
  · apply mul_ne_zero (hz r hr).1
    have hh := emb_zero (show quadNorm (1-m) a c≠0 from fun he => hn' (by rw [he];ring))
    rw [eval_norm a c hr] at hh
    exact (mul_ne_zero_iff.mp hh).1
  · rw [eval_square hr,mul_pow,(hz r hr).2.1]
  intro σ
  rw [map_mul,(hz r hr).2.2 σ,eval_act,mul_assoc]

theorem Realizes.compare (hm : m≠0) (h : Realizes f u v) (h' : Realizes f U V) :
    Scaled (1-m) u v U V := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨w,hw⟩ := h'
  obtain ⟨a,c,ha⟩ := interpolate hm (fun r => w r/z r) (by
    intro r hr σ
    rw [map_div₀,(hw r hr).2.2 σ,(hz r hr).2.2 σ,mul_div_mul_left _ _ (sign_ne _ _)])
  refine ⟨a,c,eval_injective hm (fun r hr => ?_)⟩
  rw [eval_square hr,ha r hr,←(hw r hr).2.1,←(hz r hr).2.1,div_pow,
    mul_div_cancel₀ _ (pow_ne_zero 2 (hz r hr).1)]

end ReciprocalSums.SelmerCompanions
