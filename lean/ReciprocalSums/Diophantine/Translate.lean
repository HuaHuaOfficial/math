import ReciprocalSums.Diophantine.IntegralSwitch

/-! Conjugate translations of a descended geometric
cocycle are descended cocycles of translated derivatives. The
actual conjugated subgroup argument is part of the formula. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Derivative
open ReciprocalSums.Selmer Center Filter
open scoped Classical Topology

variable {χ : Quad ℚ} {m : ℚ} {L : Subgroup (cutGroup χ)} [L.Normal]
    {X Y Q Z : Geom m} {n : ℕ} {c : L → Geom m}

def turned (t : cutGroup χ) (g : L) : L :=
  ⟨t⁻¹*g.val*t,by simpa only [inv_inv] using Subgroup.Normal.conj_mem (H:=L) g.val g.property t⁻¹⟩

def translate (t : cutGroup χ) (c : L → Geom m) (g : L) :=
  move m t (c (turned t g))

theorem move_turned (t : cutGroup χ) (g : L) (X : Geom m) :
    move m t (move m (turned t g).val X)=move m g.val (move m t X) := by
  rw [←move_mul,←move_mul]
  change move m (t*(t⁻¹*g.val*t)) X=_
  rw [←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul]

theorem turned_mul (t : cutGroup χ) (g h : L) :
    turned t (g*h)=turned t g*turned t h := by
  apply Subtype.ext
  change t⁻¹*(g.val*h.val)*t=(t⁻¹*g.val*t)*(t⁻¹*h.val*t)
  group

theorem Corrects.turn {g : L} (t : cutGroup χ) {A : Geom m}
    (hA : Corrects (move m t X) n g.val A) :
    Corrects X n (turned t g).val (move m t⁻¹ A) := by
  refine ⟨hA.1.transport _,?_⟩
  rw [←map_nsmul,hA.2,map_sub,←move_mul,←move_mul,←move_mul,inv_mul_cancel,move_one]
  simp only [turned,mul_assoc]

theorem Descent.translate (h : Descent X Q n L c) (t : cutGroup χ) :
    Descent (move m t X) (move m t Q) n L (Derivative.translate t c) := by
  refine ⟨by rw [←map_nsmul,h.division],?_,?_,?_,?_⟩
  · intro g
    rw [Derivative.translate,←map_nsmul,h.torsion,map_zero]
  · intro g b
    rw [Derivative.translate,turned_mul,h.crossed,map_add,move_turned]
    rfl
  · have ht : Continuous (turned (L:=L) t) := by
      unfold turned
      fun_prop
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    have hf := (IsLocallyConstant.iff_eventually_eq c).mp h.continuous (turned t g)
    filter_upwards [(ht.tendsto g).eventually hf] with a ha
    exact congrArg (move m t) ha
  · intro g A hA
    rw [Derivative.translate,h.formula _ _ (Corrects.turn t hA),map_nsmul,
      map_sub,map_sub,move_turned,←move_mul t t⁻¹,mul_inv_cancel,move_one]

end ReciprocalSums.EllipticCurves.Derivative
