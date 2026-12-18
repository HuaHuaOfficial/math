import AstraHOne

/-! CP103. Actual quadratic descent on E(Ω): trace and anti-trace.
The only arithmetic condition needed here is torsion in the anti-part.
No division by two in the Mordell-Weil group is used. -/
noncomputable section
namespace DotsCurve.Center
open AstraSelmer
open scoped Classical

variable {m : ℚ} {χ : Quad ℚ}

def overQuadratic (m : ℚ) (χ : Quad ℚ) : AddSubgroup (Geom m) where
  carrier := {P | ∀ σ, χ σ = 1 → act m σ P = P}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro P Q hp hq σ hs
    rw [act_add, hp σ hs, hq σ hs]
  neg_mem' := by
    intro P hp σ hs
    rw [act_neg,hp σ hs]

def anti (m : ℚ) (χ : Quad ℚ) : AddSubgroup (Geom m) where
  carrier := {P | ∀ σ, act m σ P = if χ σ = 1 then P else -P}
  zero_mem' := by intro σ; simp
  add_mem' := by
    intro P Q hp hq σ
    rw [act_add,hp σ,hq σ]
    split <;> simp [add_comm]
  neg_mem' := by
    intro P hp σ
    rw [act_neg,hp σ]
    split <;> rfl

theorem coset_action (P : overQuadratic m χ) {σ τ : Γ ℚ} (h : χ σ = χ τ) :
    act m σ P.val = act m τ P.val := by
  have hp := P.property (τ⁻¹ * σ) (by rw [map_mul,map_inv,h,inv_mul_cancel])
  calc
    _ = act m (τ * (τ⁻¹ * σ)) P.val := by rw [mul_inv_cancel_left]
    _ = _ := by rw [act_mul,hp]

theorem trace_split (P : overQuadratic m χ) :
    ∃ (T : Points m) (Q : anti m χ), base m T + Q.val = 2 • P.val := by
  by_cases h : χ = 1
  · obtain ⟨T,hT⟩ := (act_fixed P.val).mp (fun σ => P.property σ (by rw [h];rfl))
    refine ⟨T+T, 0, ?_⟩
    have he : base m (T+T)=base m T+base m T := onPoints_add _ _ _ _
    rw [he,hT,AddSubgroup.coe_zero,add_zero,two_nsmul]
  obtain ⟨s,hs⟩ : ∃ s, χ s ≠ 1 := by
    by_contra! hn
    apply h
    ext s : 1
    exact hn s
  have hsum (σ : Γ ℚ) :
      act m σ (P.val + act m s P.val) = P.val + act m s P.val := by
    rw [act_add, ← act_mul]
    by_cases ht : χ σ = 1
    · rw [P.property σ ht, coset_action P (σ:=σ*s) (τ:=s) (by rw [map_mul,ht,one_mul])]
    · have he := (Int.units_eq_one_or (χ σ)).resolve_left ht
      have hf := (Int.units_eq_one_or (χ s)).resolve_left hs
      rw [coset_action P (he.trans hf.symm), P.property (σ*s) (by rw [map_mul,he,hf];simp),
        add_comm]
  have hd : P.val - act m s P.val ∈ anti m χ := by
    intro σ
    rw [act_sub, ← act_mul]
    by_cases ht : χ σ = 1
    · rw [ite_eq_left ht, P.property σ ht, coset_action P (σ:=σ*s) (τ:=s) (by rw [map_mul,ht,one_mul])]
    · have he := (Int.units_eq_one_or (χ σ)).resolve_left ht
      have hf := (Int.units_eq_one_or (χ s)).resolve_left hs
      rw [ite_eq_right ht, coset_action P (he.trans hf.symm), P.property (σ*s) (by rw [map_mul,he,hf];simp),
        neg_sub]
  obtain ⟨T,hT⟩ := (act_fixed _).mp hsum
  refine ⟨T, ⟨_,hd⟩, ?_⟩
  change base m T + (P.val - act m s P.val) = 2 • P.val
  rw [hT,two_nsmul]
  abel

theorem rational_of_quadratic (P : overQuadratic m χ) (hp : ¬IsOfFinAddOrder P.val)
    (ha : ∀ Q : anti m χ, IsOfFinAddOrder Q.val) :
    ∃ T : Points m, ¬IsOfFinAddOrder T := by
  obtain ⟨T,Q,hT⟩ := trace_split P
  refine ⟨T,fun h => hp ?_⟩
  have hb : IsOfFinAddOrder (base m T) :=
    (pointHom (ι ℚ) (m:=m) (n:=ι ℚ m) rfl).isOfFinAddOrder h
  have ht := hb.add (ha Q)
  rw [hT] at ht
  exact ht.of_nsmul (by decide)

end DotsCurve.Center
#print axioms DotsCurve.Center.coset_action
#print axioms DotsCurve.Center.trace_split
#print axioms DotsCurve.Center.rational_of_quadratic
