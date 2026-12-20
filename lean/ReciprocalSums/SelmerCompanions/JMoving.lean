import ReciprocalSums.SelmerCompanions.JSigns

/-!
# Moving a local representative away from exceptional coordinates

The four geometric two-torsion points give finite fibers of doubling.
An infinite set of rational translations therefore avoids any finite set
of prescribed doubles.
-/
noncomputable section
namespace ReciprocalSums.SelmerCompanions
open WeierstrassCurve
open ReciprocalSums.Selmer (Ω Γ ι)
open scoped Classical

variable {k : Type} [Field k] [CharZero k] {m D : k}

theorem finite_kernel (hm : m≠0) (hl : m≠1) (hd : D≠0) :
    {P : Geom m D | P+P=0}.Finite := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (ι k m) (show 0<2 by decide)
  let t := T₀ (emb_zero hm) (emb_one hl) (emb_zero hd)
  let u := T (emb_zero hm) (emb_one hl) (emb_zero hd) hr
  let v := T (emb_zero hm) (emb_one hl) (emb_zero hd) ((neg_sq r).trans hr)
  have h : ({0,t,u,v} : Set (Geom m D)).Finite := by simp
  exact h.subset fun P hP => two_cases (emb_zero hm) (emb_one hl) (emb_zero hd) hr P hP

theorem finite_halves (hm : m≠0) (hl : m≠1) (hd : D≠0) (Q : Geom m D) :
    {P : Geom m D | P+P=Q}.Finite := by
  obtain ⟨R,hR⟩ := geometric_half (emb_zero hm) (emb_one hl) (emb_zero hd) Q
  apply ((finite_kernel hm hl hd).image (fun P => P+R)).subset
  intro P hP
  exact ⟨P-R,show P-R+(P-R)=0 by rw [sub_add_sub_comm,hR,show P+P=Q from hP,sub_self],
    sub_add_cancel _ _⟩

omit [CharZero k] in
theorem base_injective (m D : k) : Function.Injective (base m D) := by
  intro P Q h
  cases P with
  | zero => cases Q <;> cases h; rfl
  | some x y hp =>
    cases Q with
    | zero => cases h
    | some u v hq =>
      rw [base,onPoints_some,onPoints_some,Affine.Point.some.injEq] at h
      rw [Affine.Point.some.injEq]
      exact ⟨(ι k).injective h.1,(ι k).injective h.2⟩

theorem avoid_doubles (hm : m≠0) (hl : m≠1) (hd : D≠0) [Infinite (Points m D)]
    (R : Geom m D) {S : Set (Geom m D)} (hS : S.Finite) :
    ∃ P : Points m D, R+base m D P+(R+base m D P)∉S := by
  let g (P : Points m D) := R+base m D P
  have hg : Function.Injective g := fun _ _ h => base_injective _ _ (add_left_cancel h)
  have hU : (⋃ Q ∈ S, {P : Geom m D | P+P=Q}).Finite :=
    hS.biUnion fun Q _ => finite_halves hm hl hd Q
  obtain ⟨P,hP⟩ := (hU.preimage hg.injOn).exists_notMem
  exact ⟨P,fun h => hP (Set.mem_iUnion₂.mpr ⟨g P+g P,h,rfl⟩)⟩

theorem avoid_affine (hm : m≠0) (hl : m≠1) (hd : D≠0) [Infinite (Points m D)]
    (R : Geom m D) (hR : ∀ σ, act m D σ (R+R)=R+R) (b : k) :
    ∃ (P : Points m D) (x y : k) (hx : (J m D).Nonsingular x y), x≠0 ∧ y≠0 ∧ x≠b ∧
      R+base m D P+(R+base m D P)=base m D (.some x y hx) := by
  let a := ι k b
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq
    (a*(a^2-2*(ι k D)*(1+ι k m)*a+(ι k D)^2*(1-ι k m)^2)) (show 0<2 by decide)
  have hw' : (J (ι k m) (ι k D)).Nonsingular a w :=
    (smooth (emb_zero hm) (emb_one hl) (emb_zero hd)).mpr hw
  have hn' : (J (ι k m) (ι k D)).Nonsingular a (-w) :=
    (smooth (emb_zero hm) (emb_one hl) (emb_zero hd)).mpr ((neg_sq _).trans hw)
  let A : Geom m D := .some a w hw'
  let B : Geom m D := .some a (-w) hn'
  obtain ⟨P,hP⟩ := avoid_doubles hm hl hd R (((finite_kernel hm hl hd).insert B).insert A)
  let Q := R+base m D P+(R+base m D P)
  have h₂ : Q+Q≠0 := fun h => hP (Or.inr (Or.inr h))
  have hfix : ∀ σ, act m D σ Q=Q := by
    intro σ
    unfold Q
    rw [add_add_add_comm,act_add,hR,act_add,act_base]
  obtain ⟨T,hT⟩ := (act_fixed Q).mp hfix
  cases T with
  | zero => rw [←hT] at h₂; exact (h₂ rfl).elim
  | some x y hx =>
    rw [base,onPoints_some] at hT
    have hy : y≠0 := by
      intro he
      apply h₂
      rw [←hT]
      exact Affine.Point.add_self_of_Y_eq (by rw [neg_y,he,map_zero,neg_zero])
    have hx' : x≠0 := by
      intro he
      exact pow_ne_zero 2 hy (by rw [equation.mp hx.1,he,zero_mul])
    refine ⟨P,x,y,hx,hx',hy,?_,hT.symm⟩
    intro he
    subst x
    have hw₀ : (ι k y)^2=w^2 := (equation.mp
      ((nonsingular_map (ι k) (m:=m) (D:=D) rfl rfl b y).mpr hx).1).trans hw.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw₀ with h|h
    · exact hP (Or.inl (hT.symm.trans (show _=A by unfold A;rw [Affine.Point.some.injEq];exact ⟨rfl,h⟩)))
    exact hP (Or.inr (Or.inl (hT.symm.trans (show _=B by unfold B;rw [Affine.Point.some.injEq];exact ⟨rfl,h⟩))))

end ReciprocalSums.SelmerCompanions
