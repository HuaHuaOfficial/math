import DotsTransferBound

/-! CP129. A one-way geometric isogeny suffices: pull back the
primitive of a vanishing class. No dual isogeny or exact sequence
of finite Selmer groups is assumed. -/
noncomputable section
namespace DotsCurve.Center.System
open AddCommGroup
open scoped Classical
variable {D E : System} (f : Map D E) (hs : Function.Surjective f.f)
    {d : ℕ} (hd : ∀ P, f.f P = 0 → (2:ℕ)^d • P = 0)

include hs hd in
theorem transfer_kernel (x : D.Sel) (hx : f.onSel x = 0) : (2:ℕ)^d • x = 0 := by
  obtain ⟨z,rfl⟩ := D.cls_surj x
  rw [Map.onSel_cls,E.cls_zero] at hx
  obtain ⟨P,hP,hz⟩ := hx
  obtain ⟨Q,rfl⟩ := hs P
  obtain ⟨n,hn⟩ := mem_primaryComponent.mp hP
  rw [←map_nsmul]
  refine (D.cls_zero _).mpr ⟨(2:ℕ)^d • Q,mem_primaryComponent.mpr ⟨n,?_⟩,?_⟩
  · rw [←mul_smul,mul_comm,mul_smul]
    exact hd _ ((map_nsmul _ _ _).trans hn)
  rw [map_nsmul]
  change (2:ℕ)^d • D.diff Q = (2:ℕ)^d • z.val
  funext σ
  rw [Pi.smul_apply,Pi.smul_apply,←sub_eq_zero,←smul_sub]
  apply hd
  rw [map_sub,sub_eq_zero]
  have hh := congrFun hz σ
  rw [Map.push_apply] at hh
  change f.f (D.ρ σ Q-Q) = _
  rw [map_sub,f.eq]
  exact hh

include hs hd in
theorem transfer_tate [Finite E.Sel] : Subsingleton (Tate D.Sel) :=
  tate_zero_of_transfer f.onSel (pow_ne_zero d (by decide))
    (fun x hx => transfer_kernel f hs hd x hx)

include hs hd in
theorem transfer_exponent [Subsingleton E.Sel] (x : D.Sel) : (2:ℕ)^d • x = 0 :=
  transfer_kernel f hs hd x (Subsingleton.elim _ _)

end DotsCurve.Center.System
#print axioms DotsCurve.Center.System.transfer_kernel
#print axioms DotsCurve.Center.System.transfer_tate
#print axioms DotsCurve.Center.System.transfer_exponent
