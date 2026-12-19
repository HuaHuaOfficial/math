import ReciprocalSums.TraceMatrices.Lift

/-! Closed point input over k; separability and an orbit enumeration are not needed. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceMatrices
open Polynomial
open scoped Classical
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}

def recovered (m : k) (f B : k[X]) : Prop :=
  ∃ u v : k[X], u*(2*B)+v*f=1 ∧ Checks m (f.natDegree-1) (f^2) (newton m B u)

lemma recovered.ordinary (hf : f.Monic) (hd : 0 < f.natDegree)
    (hc : f ∣ B^2-cubic m) (hr : recovered m f B) : Ordinary m := by
  obtain ⟨u,v,hi,hs⟩ := hr
  exact (lifted hf (by omega : f.natDegree = f.natDegree-1+1) hc hi hs).ordinary

variable {L : Type*} [Field L] [Algebra k L] {x y : L}

lemma closed_input [CharZero L] (hx : IsIntegral k x) (hy : y ≠ 0)
    (he : y^2=x*(x-1)*(x-algebraMap k L m)) (hb : aeval x B = y) :
    let f := minpoly k x
    f.Monic ∧ 0 < f.natDegree ∧ f ∣ B^2-cubic m ∧ IsCoprime (2*B) f := by
  refine ⟨minpoly.monic hx,minpoly.natDegree_pos hx,?_,?_⟩
  · apply minpoly.dvd
    simp [cubic,hb,he]
  symm
  apply (minpoly.irreducible hx).coprime_iff_not_dvd.mpr
  rintro ⟨a,ha⟩
  have h0 := congrArg (aeval x) ha
  simp only [map_mul,map_ofNat,hb,minpoly.aeval,zero_mul] at h0
  exact mul_ne_zero (by norm_num) hy h0

theorem closed_point [CharZero L] (hx : IsIntegral k x) (hy : y ≠ 0)
    (he : y^2=x*(x-1)*(x-algebraMap k L m)) (hb : aeval x B = y)
    (hs : ∀ u v : k[X], u*(2*B)+v*(minpoly k x)=1 →
      Checks m ((minpoly k x).natDegree-1) ((minpoly k x)^2) (newton m B u)) :
    Ordinary m := by
  obtain ⟨hm,hp,hd,⟨u,v,hv⟩⟩ := closed_input hx hy he hb
  exact recovered.ordinary hm hp hd ⟨u,v,hv,hs u v hv⟩

end ReciprocalSums.TraceMatrices
