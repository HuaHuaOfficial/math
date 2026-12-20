import ReciprocalSums.LocalFields.OneLocal
import ReciprocalSums.Arithmetic.Ordinary

/-! A single automorphism flipping the square root of two and
fixing every odd rational integer's square roots simultaneously. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Frobenius
open NumberField Ideal ReciprocalSums.OnePlace
open scoped Classical

def PrimaryFix (σ : GI) : Prop :=
  ∀ (x : ZI) (a : ℤ), x^2=(a:ZI) → (4:ℤ)∣a-1 → σ • x=x

theorem primary_fix {σ : GI} (h : AtInertia 2 σ) : PrimaryFix σ := by
  intro x a hx ha
  rcases G5.RootChar.int_root_sign hx σ with he|he
  · exact he
  obtain ⟨Q,hQ,hc,hg⟩ := h
  have h4 : (4:ZI) ∣ x^2-(1:ZI)^2 := by
    rw [hx,one_pow]
    simpa using map_dvd (Int.castRingHom ZI) ha
  have hq : x ∈ Q := half_flip hg (smul_one σ) he h4
  have h2 : (2:ZI) ∈ Q := by
    rw [←Ideal.Quotient.eq_zero_iff_mem,map_ofNat]
    exact CharP.cast_eq_zero _ 2
  have hf : (4:ZI) ∈ Q := by
    rw [show (4:ZI)=2*2 by norm_num]
    exact Q.mul_mem_left _ h2
  apply False.elim
  apply hQ.ne_top
  apply (Ideal.eq_top_iff_one _).mpr
  simpa using Q.sub_mem (Q.pow_mem_of_mem hq 2 (by decide)) (Q.mem_of_dvd h4 hf)

theorem primary_pair {i z : ZI} (hi : i^2= -1) (hz : z^2=2) :
    ∃ σ : GI, σ • i=i ∧ σ • z= -z ∧ PrimaryFix σ := by
  have hi' : i^2= -((1:ℕ):ZI) := by simpa
  have hs : (i*z)^2= -((2:ℕ):ZI) := by rw [mul_pow,hi,hz];norm_num
  obtain ⟨a,ha',ha⟩ := inertia_flip Nat.prime_two hz
  obtain ⟨t,ht⟩ := neg_flip (by decide) hs
  obtain ⟨b,hb',hb⟩ := G5.RootChar.refine_to_inertia (n:= -2)
    (by exact Nat.prime_two.squarefree) Nat.prime_two (by norm_num) (by simpa using hs) ht
  rcases neg_sign hi' a with h|h
  · exact ⟨a,h,ha,primary_fix ha'⟩
  have hn : i*z≠ -(i*z) := Ne.symm (G5.RootChar.neg_root_ne (by
    intro e
    rw [e] at hs
    norm_num at hs))
  rw [i_mul] at hb
  rcases neg_sign hi' b with h₁|h₁ <;> rcases root_sign (p:=2) hz b with h₂|h₂
  · exact (hn (by rwa [h₁,h₂] at hb)).elim
  · exact ⟨b,h₁,h₂,primary_fix hb'⟩
  · refine ⟨a*b,by rw [mul_smul,h₁,smul_neg,h,neg_neg],by rw [mul_smul,h₂,ha],?_⟩
    intro x n hx hd
    rw [mul_smul,primary_fix hb' x n hx hd,primary_fix ha' x n hx hd]
  exact (hn (by rwa [h₁,h₂,neg_mul_neg] at hb)).elim

theorem odd_action {i : ZI} {σ : GI} (hi : i^2= -1) (hσ : σ • i=i)
    (hp : PrimaryFix σ) {t : ℕ} (ht : Odd t) {x : ZI} (hx : x^2=(t:ZI)) :
    σ • x=x := by
  have ht' : t%2=1 := Nat.odd_iff.mp ht
  by_cases he : t%4=1
  · exact hp x t (by simpa) (by omega)
  have hs : (i*x)^2= ((-(t:ℤ)):ZI) := by rw [mul_pow,hi,hx];push_cast;ring
  have h := hp (i*x) (-(t:ℤ)) (by simpa using hs) (by omega)
  rw [i_mul,hσ] at h
  exact mul_left_cancel₀ (by intro e;rw [e] at hi;norm_num at hi : i≠0) h

theorem odd_switch_all :
    ∃ σ : GI, (∀ z : AA, z^2=2 → σ z= -z) ∧
      ∀ (t : ℕ), Odd t → ∀ x : AA, x^2=(t:AA) → σ x=x := by
  obtain ⟨i,hi⟩ := ZI_pow (p:=2) (-1)
  obtain ⟨z,hz⟩ := ZI_pow (p:=2) 2
  obtain ⟨σ,hσ,hz',hp⟩ := primary_pair hi hz
  refine ⟨σ,fun w hw => ?_,fun t ht x hx => ?_⟩
  · have he : (z:AA)^2=2 := by
      change (algebraMap ZI AA z)^2=2
      rw [←map_pow,hz,map_ofNat]
    have hf : σ (z:AA)= -(z:AA) := congrArg (fun x : ZI => (x:AA)) hz'
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hw.trans he.symm) with h|h <;>
      rw [h] <;> simp [hf]
  obtain ⟨u,hu⟩ := ZI_pow (p:=2) (t:ZI)
  have he : (u:AA)^2=(t:AA) := by exact_mod_cast hu
  have hf : σ (u:AA)=u := congrArg (fun x : ZI => (x:AA)) (odd_action hi hσ hp ht hu)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans he.symm) with h|h <;>
    rw [h] <;> simp [hf]

theorem odd_switch (N : ℕ) :
    ∃ σ : GI, (∀ z : AA, z^2=2 → σ z= -z) ∧
      ∀ (t : ℕ), t ≤ N → Odd t → ∀ x : AA, x^2=(t:AA) → σ x=x := by
  obtain ⟨σ,hσ,h⟩ := odd_switch_all
  exact ⟨σ,hσ,fun t _ => h t⟩

end ReciprocalSums.Frobenius
