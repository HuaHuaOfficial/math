import ReciprocalSums.TateRepresentations.TatePure
import ReciprocalSums.TateModule.TateDigits

/-! Detect a matrix layer from the action on a chosen pair of
torsion points, with no implicit lifting of a mod-four basis change. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.TateModule

theorem digit_diff {n : ℕ} {A B : T} (h : digitMat n A=digitMat n B) :
    ∃ X : T, A=B+(2:ℤ_[2])^n • X := by
  have hi (i j : Fin 2) : (2:ℤ_[2])^n ∣ (A-B) i j := by
    have hs := PadicInt.ker_toZModPow (p:=2) n
    rw [Nat.cast_ofNat] at hs
    rw [←Ideal.mem_span_singleton,←hs,RingHom.mem_ker,
      Matrix.sub_apply,map_sub,sub_eq_zero]
    exact congrArg (fun C => C i j) h
  choose X hX using hi
  exact ⟨Matrix.of X,sub_eq_iff_eq_add'.mp (Matrix.ext fun i j => hX i j)⟩

theorem Layer.digits {A B : T} {x : F} (hb : Layer 1 B x)
    (h : digitMat 2 A=digitMat 2 B) : Layer 1 A x := by
  obtain ⟨X,rfl,rfl⟩ := hb
  obtain ⟨Y,hY⟩ := digit_diff h
  refine ⟨X+(2:ℤ_[2])^1 • Y,?_,?_⟩
  · rw [hY,add_assoc,smul_add,←mul_smul,←pow_add]
  · rw [map_add,red_even (by decide),add_zero]

variable {M : Type*} [AddCommGroup M] {U : Axes M} {f : M →+ M} {A : T}

theorem desc_one (h : Describes U f A)
    (hp : f (U.P.point 1)=U.P.point 1) (hq : f (U.Q.point 1)=U.Q.point 1) :
    red A=1 := by
  obtain ⟨X,hX⟩ := digit_diff (matrix_equal U h (matrix_id U) 1 hp hq)
  exact Near.red_eq (n:=1) ⟨X,hX⟩ (by decide)

theorem desc_two (h : Describes U f A) {a b c d : ℤ}
    (hp : f (U.P.point 2)=combine U 2 a b) (hq : f (U.Q.point 2)=combine U 2 c d)
    {x : F} (hx : Layer 1 !![(a:ℤ_[2]), (c:ℤ_[2]);(b:ℤ_[2]),(d:ℤ_[2])] x) :
    Layer 1 A x := by
  apply hx.digits
  obtain ⟨i,j,hi,hj,hP⟩ := h.1 2
  obtain ⟨r,s,hr,hs,hQ⟩ := h.2 2
  obtain ⟨ha,hb⟩ := (coordinates_iff U 2).mp (hP.trans hp)
  obtain ⟨hc,hd⟩ := (coordinates_iff U 2).mp (hQ.trans hq)
  have entry (a b : ℤ) {x : ℤ_[2]} (ht : digits 2 x=a) (he : (2:ℤ)^2 ∣ a-b) :
      digits 2 x = digits 2 (b:ℤ_[2]) := by
    rw [ht,map_intCast,ZMod.intCast_eq_intCast_iff_dvd_sub]
    rw [←neg_sub,dvd_neg]
    simpa using he
  apply Matrix.ext
  intro u v
  fin_cases u <;> fin_cases v
  · exact entry i a hi ha
  · exact entry r c hr hc
  · exact entry j b hj hb
  · exact entry s d hs hd

end ReciprocalSums.EllipticCurves.TateImage
