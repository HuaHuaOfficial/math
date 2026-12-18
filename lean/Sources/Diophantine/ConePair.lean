import DotsConeLinear

/-! CP223. A normalized self-dual cone. Both symmetry signs are
allowed. The duality on the enlarged complex and the local
reciprocity comparison are constructed, not part of the input.
An adjoint specified only up to homotopy can be rectified. -/
noncomputable section
namespace DotsCurve.Switch.Cone
open Matrix
open scoped Classical
variable {I R : Type*} [Fintype I] [CommRing R]
    {D J : Matrix I I R} {B : Matrix I (Fin 2) R}
    {F K : Matrix (Fin 2) I R} {H : Matrix (Fin 2) (Fin 2) R}
    {e : R}

def Paired (e : R) (D J : Matrix I I R) : Prop :=
  ∀ x y : I → R, (D *ᵥ x) ⬝ᵥ (J *ᵥ y) = e * ((J *ᵥ x) ⬝ᵥ (D *ᵥ y))

theorem Paired.chain (h : Paired e D J) :
    Dᵀ * J = (e • Jᵀ) * D := by
  classical
  apply Matrix.ext_iff_mulVec.mpr
  intro y
  ext i
  have he := h (Pi.single i 1) y
  rw [dotProduct_comm (D *ᵥ _),←dotProduct_transpose_mulVec D,
    dotProduct_comm (J *ᵥ Pi.single i 1),←dotProduct_transpose_mulVec J,
    single_dotProduct,single_dotProduct,one_mul,one_mul] at he
  rw [←mulVec_mulVec,←mulVec_mulVec,smul_mulVec,Pi.smul_apply,smul_eq_mul]
  exact he

theorem Paired.adjoint (h : Paired e D J) (B : Matrix I (Fin 2) R) :
    Adjunction D B (Bᵀ * J) J :=
  ⟨⟨_, h.chain⟩, ⟨0,by rw [Matrix.zero_mul,add_zero]⟩⟩

theorem local_pair (x : I → R) (t : Fin 2 → R) :
    (B *ᵥ t) ⬝ᵥ (J *ᵥ x) = t ⬝ᵥ ((Bᵀ * J) *ᵥ x) := by
  rw [←mulVec_mulVec,dotProduct_transpose_mulVec,dotProduct_comm]

theorem dot_join (x y : I → R) (s t : Fin 2 → R) :
    join x s ⬝ᵥ join y t = x ⬝ᵥ y + s ⬝ᵥ t := by
  simp [join,dotProduct,Fin.sum_univ_two,add_assoc]

def liftDual (e : R) (J : Matrix I I R) : Matrix (Plus I) (Plus I) R :=
  twice J 0 0 ((-e) • 1)

theorem liftDual_join (x : I → R) (t : Fin 2 → R) :
    liftDual e J *ᵥ join x t=join (J *ᵥ x) ((-e) • t) := by
  rw [liftDual,twice_join,zero_mulVec,zero_mulVec,add_zero,neg_zero,zero_add,smul_mulVec,one_mulVec]

theorem Paired.enlarge (h : Paired e D J) (he : e*e=1)
    (hH : ∀ s t : Fin 2 → R, (H *ᵥ s) ⬝ᵥ t = e*(s ⬝ᵥ (H *ᵥ t)))
    (B : Matrix I (Fin 2) R) :
    Paired e (twice D B (Bᵀ * J) H) (liftDual e J) := by
  have key (x y : I → R) (s t : Fin 2 → R) :
      (twice D B (Bᵀ * J) H *ᵥ join x s) ⬝ᵥ (liftDual e J *ᵥ join y t) =
      e*((liftDual e J *ᵥ join x s) ⬝ᵥ (twice D B (Bᵀ * J) H *ᵥ join y t)) := by
    rw [twice_join,twice_join,liftDual_join,liftDual_join,dot_join,dot_join,
      add_dotProduct,dotProduct_add,h,local_pair,
      dotProduct_comm (J *ᵥ x) (B *ᵥ t),local_pair,dotProduct_smul,smul_dotProduct,
      smul_eq_mul,smul_eq_mul,add_dotProduct,dotProduct_add,hH,
      neg_dotProduct,dotProduct_neg,dotProduct_comm ((Bᵀ * J) *ᵥ x)]
    linear_combination -(s ⬝ᵥ ((Bᵀ * J) *ᵥ y)) * he
  intro a b
  simpa only [join_parts] using key (top a) (top b) (bot a) (bot b)

theorem rectify (hk : Bᵀ * J=F + K * D)
    {x : I → R} {t : Fin 2 → R} (hp : D *ᵥ x+B *ᵥ t=0) (hq : F *ᵥ x=H *ᵥ t) :
    twice D B (Bᵀ * J) (H - K * B) *ᵥ join x t=0 := by
  rw [twice_join,joined_zero]
  refine ⟨hp,?_⟩
  rw [hk,add_mulVec,←mulVec_mulVec,eq_neg_of_add_eq_zero_left hp,mulVec_neg,hq,
    sub_mulVec,←mulVec_mulVec]
  abel

end DotsCurve.Switch.Cone
#print axioms DotsCurve.Switch.Cone.Paired.enlarge
#print axioms DotsCurve.Switch.Cone.rectify