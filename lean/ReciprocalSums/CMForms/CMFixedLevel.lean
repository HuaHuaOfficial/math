import ReciprocalSums.Diophantine.Distribution
import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.NumberField
import ReciprocalSums.CMForms.CMTracePeak

/-! Fixed-level bounded division. No finite-generation or uniformity
in a varying field is assumed. The one open stabilizer is essential. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Derivative.Bounded
open WeierstrassCurve ReciprocalSums.Selmer Center IntermediateField
open scoped Classical

theorem small_divisions {K : Type} [Field K] [NumberField K] [DecidableEq K] (W : Affine K)
    [W.IsElliptic] (P : W.Point) (h : ∀a:ℕ,∃ Q:W.Point,(2^a:ℕ) • Q=P) :
    IsOfFinAddOrder P := by
  obtain ⟨C,hC⟩ := Affine.approx_parallelogram_law W
  let B := C+(0:W.Point).naiveHeight
  have step (Q:W.Point) : Q.naiveHeight ≤ max B ((2:ℕ) • Q).naiveHeight := by
    have ht := (abs_le.mp (hC Q Q)).1
    rw [sub_self] at ht
    rw [two_smul]
    apply le_max_iff.mpr
    by_cases hQ : Q.naiveHeight≤B
    · exact Or.inl hQ
    right
    have hh := lt_of_not_ge hQ
    dsimp [B] at hh
    have hp : 0≤Q.naiveHeight := by
      rw [Affine.Point.naiveHeight_eq_logHeight]
      exact Height.logHeight_nonneg _
    linarith
  have bound (a:ℕ) (Q:W.Point) : Q.naiveHeight ≤ max B ((2^a:ℕ) • Q).naiveHeight := by
    induction a generalizing Q with
    | zero => simp
    | succ a ih =>
      rw [pow_succ,mul_smul]
      exact (step Q).trans (max_le (le_max_left _ _) (ih _))
  choose Y hY using h
  let S := {Q:W.Point | Q.naiveHeight ≤ max B P.naiveHeight}
  have hs : S.Finite := Affine.finite_naiveHeight_le W _
  let := hs.fintype
  let f : ℕ→S := fun a=>⟨Y a,by
    have ht := bound a (Y a)
    rw [hY] at ht
    exact ht⟩
  obtain ⟨i,j,hne,he⟩ : ∃ i j:ℕ,i≠j ∧ f i=f j := by
    by_contra! hr
    have hi : Function.Injective f := fun i j hij=>Classical.byContradiction fun hn=>hr i j hn hij
    exact (inferInstance : Infinite ℕ).not_finite (Finite.of_injective f hi)
  have hit (i j:ℕ) (hij:i<j) (he:f i=f j) : IsOfFinAddOrder P := by
    have hy : Y i=Y j := congrArg Subtype.val he
    have hp : (2:ℕ)^i<2^j := Nat.pow_lt_pow_right (by decide) hij
    have hz : IsOfFinAddOrder (Y j) := by
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2^j-2^i,by omega,?_⟩
      have hh : (2^j-2^i:ℕ) • Y j+(2^i:ℕ) • Y j=0+(2^i:ℕ) • Y j := by
        rw [←add_smul,Nat.sub_add_cancel hp.le,hY,zero_add,←hy,hY]
      exact add_right_cancel hh
    rw [←hY j]
    obtain ⟨a,ha,he'⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hz
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨a,ha,by rw [smul_comm,he',smul_zero]⟩
  exact (lt_or_gt_of_ne hne).elim (fun e=>hit i j e he) (fun e=>hit j i e he.symm)

variable {χ:Quad ℚ} {J:Type} [Group J] (Δ:Distribution χ J) {m:ℚ}
def subgroup : Subgroup (Γ ℚ) := Δ.π.ker.map (cutGroup χ).subtype
abbrev field := fixedField (subgroup Δ)

theorem field_finite : FiniteDimensional ℚ (field Δ) := by
  have h : IsOpen (subgroup Δ:Set (Γ ℚ)) :=
    (cut_open χ).isOpenMap_subtype_val _ Δ.openKer
  have he : (field Δ).fixingSubgroup=subgroup Δ :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨subgroup Δ,(subgroup Δ).isClosed_of_isOpen h⟩
  apply (InfiniteGalois.isOpen_iff_finite _).mp
  change IsOpen ((field Δ).fixingSubgroup:Set (Γ ℚ))
  rw [he]
  exact h

abbrev param (m:ℚ) := algebraMap ℚ (field Δ) m
def embed (m:ℚ) : Points (param Δ m) →+ Geom m :=
  pointHom (field Δ).val.toRingHom rfl

theorem lift (P:Geom m) (hp:∀g∈Δ.π.ker,move m g P=P) :
    ∃ Q:Points (param Δ m),embed Δ m Q=P := by
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some x y hx =>
    have he (σ:Γ ℚ) (h:σ∈subgroup Δ) : σ x=x ∧ σ y=y := by
      obtain ⟨g,hg,rfl⟩ := h
      have ht := hp g hg
      change act m g.val (.some x y hx)=.some x y hx at ht
      rw [act_some,Affine.Point.some.injEq] at ht
      exact ht
    let u:field Δ := ⟨x,(mem_fixedField_iff _ _).mpr fun σ h=>(he σ h).1⟩
    let v:field Δ := ⟨y,(mem_fixedField_iff _ _).mpr fun σ h=>(he σ h).2⟩
    exact ⟨.some u v ((nonsingular_map (field Δ).val.toRingHom
      (m:=param Δ m) rfl u v).mp hx),rfl⟩

theorem geometric (hm:m≠0) (hl:m≠1) (P:Geom m)
    (h:∀a:ℕ,∃Q:Geom m,(2^a:ℕ) • Q=P ∧ ∀g∈Δ.π.ker,move m g Q=Q) :
    IsOfFinAddOrder P := by
  let : FiniteDimensional ℚ (field Δ) := field_finite Δ
  let : NumberField (field Δ) := NumberField.of_module_finite ℚ (field Δ)
  let : (E (param Δ m)).IsElliptic := elliptic
    ((map_ne_zero_iff _ (algebraMap ℚ (field Δ)).injective).mpr hm)
    ((map_ne_one_iff _ (algebraMap ℚ (field Δ)).injective).mpr hl)
  have hi : Function.Injective (embed Δ m) :=
    onPoints_injective (field Δ).val.toRingHom rfl
  choose Q he hf using h
  choose R hR using fun i=>lift Δ (Q i) (hf i)
  have hh (i:ℕ) : embed Δ m ((2^i:ℕ) • R i)=P := by rw [map_nsmul,hR,he]
  have ht := small_divisions (E (param Δ m)) ((2^0:ℕ) • R 0)
    (fun i=>⟨R i,hi ((hh i).trans (hh 0).symm)⟩)
  obtain ⟨a,ha,hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨a,ha,by rw [←hh 0,←map_nsmul,hz,map_zero]⟩

end ReciprocalSums.EllipticCurves.Derivative.Bounded
end

/-! The integral Kummer test at one *fixed* actual height.
The lower bound on precision depends on the height. No choice of
section, of division point, or of the geometric correction enters it. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open AxisPair Tate Velu ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {r n N q k:ℕ} {F:Form r N}
  {o:Oriented A F} {π:A→+*ZMod N} {H J:AddSubgroup A}
  {ιc:AA→+*ℂ} {M:Model} {m:ℚ} {L D:PeriodPair} {T S:Tables ιc N}
  {c:ℂ} {χ:Quad ℚ}

open _root_.ReciprocalSums.EllipticCurves.Derivative.Distribution
open _root_.ReciprocalSums.EllipticCurves.Derivative.Bounded
variable {K:Type} [CommGroup K] [Fintype K] {Δ:Distribution χ K}
  {X Q : Geom m} {a b d:ℕ} {C:Δ.π.ker→Geom m}
  {w:K→*Cyc (n+1)} {s:ZMod (2^(n+1))}

def twinPoint (Δ:Distribution χ K) (w:K→*Cyc (n+1)) (X:Geom m)
    (s:ZMod (2^(n+1))) := chunk Δ w X s-chunk Δ w X (s+2^n)
def readPart (Δ:Distribution χ K) (w:K→*Cyc (n+1)) (C:Δ.π.ker→Geom m)
    (s:ZMod (2^(n+1))) (g:cutGroup χ) :=
  ∑j:K,if (w j).toAdd=s then Δ.terms C g j else 0
def twinPart (Δ:Distribution χ K) (w:K→*Cyc (n+1)) (C:Δ.π.ker→Geom m)
    (s:ZMod (2^(n+1))) (g:cutGroup χ) :=
  readPart Δ w C s g-readPart Δ w C (s+2^n) g

omit [Fintype K] in
theorem inside_term (h:Descent X Q a Δ.π.ker C)
    (hf:∀g∈Δ.π.ker,move m g X=X) (g:Δ.π.ker) (j:K) :
    Δ.terms C g.val j =
      move m g.val ((4:ℕ) • move m (Δ.lift j) Q) - (4:ℕ) • move m (Δ.lift j) Q := by
  have he : Δ.lift j * (Δ.coc g.val j).val=g.val*Δ.lift j := by
    simp only [coc,show Δ.π g.val=1 from g.property,inv_one,one_mul]
    group
  rw [terms,h.upstairs (hf _ (Δ.coc g.val j).property),map_sub,
      ←move_mul,he,move_mul,map_nsmul (move m (Δ.lift j))]

theorem inside_sum (h:Descent X Q a Δ.π.ker C) (hf:∀g∈Δ.π.ker,move m g X=X)
    (g:Δ.π.ker) (s:ZMod (2^(n+1))) :
    readPart Δ w C s g.val =
      move m g.val ((4:ℕ) • chunk Δ w Q s) - (4:ℕ) • chunk Δ w Q s := by
  unfold readPart chunk
  rw [Finset.smul_sum,map_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _=>?_
  split_ifs
  · exact inside_term h hf g j
  · rw [smul_zero,map_zero,sub_zero]

theorem inside_twin (h:Descent X Q a Δ.π.ker C) (hf:∀g∈Δ.π.ker,move m g X=X)
    (g:Δ.π.ker) :
    twinPart Δ w C s g.val =
      move m g.val ((4:ℕ) • twinPoint Δ w Q s) - (4:ℕ) • twinPoint Δ w Q s := by
  rw [twinPart,inside_sum h hf,inside_sum h hf,twinPoint,smul_sub,map_sub]
  abel

theorem twin_division (h:Descent X Q a Δ.π.ker C) :
    (2^a:ℕ) • twinPoint Δ w Q s=twinPoint Δ w X s := by
  have he (t:ZMod (2^(n+1))) : (2^a:ℕ) • chunk Δ w Q t=chunk Δ w X t := by
    unfold chunk
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _=>?_
    split_ifs
    · rw [←map_nsmul,h.division]
    · rw [smul_zero]
  rw [twinPoint,smul_sub,he,he,twinPoint]

theorem twin_lift (h:Descent X Q a Δ.π.ker C)
    (hf:∀g∈Δ.π.ker,move m g X=X) (hab:b≤a)
    {Z:Geom m} (hz:(2^b:ℕ) • Z=0)
    (hc:∀g:Δ.π.ker,(2^(a-b)*d:ℕ) • twinPart Δ w C s g.val=move m g.val Z-Z) :
    ∃Y:Geom m,(2^b:ℕ) • Y=(d*4:ℕ) • twinPoint Δ w X s ∧ ∀g∈Δ.π.ker,move m g Y=Y := by
  refine ⟨(2^(a-b)*d:ℕ) • ((4:ℕ) • twinPoint Δ w Q s)-Z,?_,?_⟩
  · rw [smul_sub,hz,sub_zero,←mul_smul,←mul_smul,
        show (2:ℕ)^b * (2^(a-b)*d) * 4=d*4*2^a by
          rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hab];ring,
        mul_smul,twin_division h]
  · intro g hg
    have hi := hc ⟨g,hg⟩
    rw [inside_twin h hf,smul_sub,←map_nsmul] at hi
    rw [map_sub]
    rw [sub_eq_iff_eq_add] at hi ⊢
    rw [hi]; abel

/-- At fixed height each non-torsion difference has a finite test
precision detecting every lift, including all arbitrary auxiliary faces
adjoined *after* the old cochain was chosen. This makes no claim about
uniformity in n, nor any assertion about the new face itself. -/
theorem stone (hm:m≠0) (hl:m≠1) (hf:∀g∈Δ.π.ker,move m g X=X)
    (hu:¬IsOfFinAddOrder (twinPoint Δ w X s)) (hd:0<d) :
    ∃ b:ℕ,∀a≥b,∀ (Q:Geom m) (C:Δ.π.ker→Geom m), Descent X Q a Δ.π.ker C →
      ∀Z:Geom m,(2^b:ℕ) • Z=0 →
      ∃g:Δ.π.ker,(2^(a-b)*d:ℕ) • twinPart Δ w C s g.val≠move m g.val Z-Z := by
  by_contra! bad
  apply hu
  have h' := ReciprocalSums.EllipticCurves.Derivative.Bounded.geometric Δ hm hl ((d*4:ℕ) • twinPoint Δ w X s) (fun b=>by
    obtain ⟨a,ha,Q,C,h,Z,hz,hc⟩ := bad b
    exact twin_lift h hf ha hz hc)
  exact h'.of_nsmul (by positivity)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end
