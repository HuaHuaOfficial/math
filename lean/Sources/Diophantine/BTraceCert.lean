import DotsBTraceMatrix

/-! A finite, effective criterion at polynomials of any prescribed even degree. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace DotsBTrace
open Polynomial
open scoped Classical
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}

def Checks (m : k) (r : ℕ) (f B : k[X]) : Prop :=
  upper r f B ≠ 0 ∧ test r f B 0 ≠ 0 ∧ test r f B 1 ≠ 0 ∧ test r f B m ≠ 0

structure Cert (m : k) (r : ℕ) (f B : k[X]) : Prop where
  monic : f.Monic
  degree_eq : f.natDegree = 2*r + 2
  congruence : f ∣ B^2 - cubic m
  dets : Checks m r f B

theorem Cert.ordinary (hc : Cert m r f B) : Ordinary m := by
  obtain ⟨hu,h₀,h₁,hm⟩ := hc.dets
  obtain ⟨v,ht,hv⟩ := choose_top hu
  obtain ⟨hq,hq0⟩ := front_degree (ht.trans_ne one_ne_zero)
  exact residual hc.degree_eq hc.congruence (transfer_trim hc.degree_eq hc.monic v hv)
    hq hq0 (transfer_congr f B v) (avoid h₀ ht hv) (avoid h₁ ht hv) (avoid hm ht hv)

lemma cert_zero {x : k} (hb : B.natDegree ≤ 1)
    (hb₀ : B.eval 0 ≠ 0) (hb₁ : B.eval 1 ≠ 0) (hbm : B.eval m ≠ 0)
    (hd : (X-C x)^2 ∣ B^2 - cubic m) :
    Cert m 0 ((X-C x)^2) B := by
  have hfg : ((X - C x)^2).natDegree = 2 := by rw [natDegree_pow,natDegree_X_sub_C,mul_one]
  have hmon := (monic_X_sub_C x).pow 2
  have he : basis ((X-C x)^2) B 0 = B := by
    rw [basis,pow_zero,mul_one,modByMonic_eq_self_iff hmon]
    exact degree_lt_degree (by omega)
  refine ⟨hmon,hfg,hd,?_⟩
  simpa [Checks,upper,test,Matrix.det_fin_one,minor,topRow,evalRow,he] using
    And.intro hb₀ (And.intro hb₁ hbm)

end DotsBTrace
#print axioms DotsBTrace.Cert.ordinary
#print axioms DotsBTrace.cert_zero
