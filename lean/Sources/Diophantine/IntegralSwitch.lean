import DotsWeightFactors
import DotsConePair

/-! CP246a. The determinant comparison needs the content of the
local vectors, not the exact Eichler–Shimura endomorphism.
Orthogonality is supplied separately by the cochain adjunction. -/
noncomputable section
namespace DotsCurve.Inert
open Evaluation Matrix
open scoped Classical
variable {R : Type*} [CommRing R] {x y : V R}

theorem Factors.dvd (h : Factors x y) {a : R} (h₀ : a∣x 0) (h₁ : a∣x 1)
    (i : Fin 2) : a∣y i := by
  obtain ⟨A,rfl⟩ := h
  rw [mulVec,dotProduct,Fin.sum_univ_two]
  exact dvd_add (dvd_mul_of_dvd_right h₀ _) (dvd_mul_of_dvd_right h₁ _)

variable [IsDomain R] [ValuationRing R]

theorem cross_dvd {x₀ x₁ y₀ y₁ : R}
    (hf : ∀ a : R, a∣x₀ → a∣x₁ → a∣y₀ ∧ a∣y₁)
    (ho : x₀*y₀+x₁*y₁=0) : x₁ ∣ y₀ := by
  rcases ValuationRing.dvd_total x₁ x₀ with h|h
  · exact (hf _ h dvd_rfl).1
  by_cases hz : x₀=0
  · exact (hf _ (by rw [hz]; exact dvd_zero _) dvd_rfl).1
  obtain ⟨c,hc⟩ := (hf _ dvd_rfl h).2
  rw [hc] at ho
  exact ⟨-c,mul_left_cancel₀ hz (by linear_combination ho)⟩

theorem Factors.cross_zero (h : Factors x y) (ho : x ⬝ᵥ y=0) : x 1∣y 0 :=
  cross_dvd (x₀:=x 0) (y₁:=y 1)
    (fun _ ha hb => ⟨h.dvd ha hb _,h.dvd ha hb _⟩)
    (by simpa only [dotProduct,Fin.sum_univ_two] using ho)

theorem Factors.cross_one (h : Factors x y) (ho : x ⬝ᵥ y=0) : x 0∣y 1 :=
  cross_dvd (x₀:=x 1) (y₁:=y 0)
    (fun _ ha hb => ⟨h.dvd hb ha _,h.dvd hb ha _⟩)
    (by rw [add_comm];simpa only [dotProduct,Fin.sum_univ_two] using ho)

theorem Factors.associated (h : Factors x y) (g : Factors y x) (ho : x ⬝ᵥ y=0) :
    Associated (x 0) (y 1) ∧ Associated (x 1) (y 0) := by
  have he : y ⬝ᵥ x=0 := (dotProduct_comm ..).trans ho
  exact ⟨associated_of_dvd_dvd (h.cross_one ho) (g.cross_zero he),
    associated_of_dvd_dvd (h.cross_zero ho) (g.cross_one he)⟩

end DotsCurve.Inert
#print axioms DotsCurve.Inert.Factors.associated

/-! CP246b. The second diagonal cofactor of the doubled cone.
Both pivots are proved, so no choice of an adapted nonzero
first coordinate is required at any prime. -/
noncomputable section
namespace DotsCurve.Switch.Cone
open Matrix Center Datum
open scoped Classical
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

abbrev prior (I : Type*) : Plus I := Sum.inl (Sum.inr ())

def flipLocal : Plus I → Plus I
  | .inl (.inl i) => .inl (.inl i)
  | .inl (.inr _) => .inr ()
  | .inr _ => .inl (.inr ())

omit [Fintype I] [DecidableEq I] in
theorem flipLocal_sq (i : Plus I) : flipLocal (flipLocal i)=i := by
  rcases i with (i|i)|i <;> rfl

def flipIndex (I : Type*) : Plus I ≃ Plus I :=
  ⟨flipLocal,flipLocal,flipLocal_sq,flipLocal_sq⟩

omit [Fintype I] [DecidableEq I] in
theorem flip_cone (M : Matrix I I R) (B : Matrix I (Fin 2) R)
    (F : Matrix (Fin 2) I R) (H : Matrix (Fin 2) (Fin 2) R) :
    (twice M B F H).submatrix (flipIndex I) (flipIndex I)=
      strict (strict M (B.col 1) (F 1) (H 1 1))
        (Sum.elim (B.col 0) (fun _ => H 1 0))
        (Sum.elim (F 0) (fun _ => -H 0 1)) (H 0 0) := by
  ext i j
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    simp [twice,strict,flipIndex,flipLocal]

omit [Fintype I] in
theorem flip_repair (M : Matrix (Plus I) (Plus I) R) :
    (M+vecMulVec (axis (prior I)) (axis (prior I))).submatrix
      (flipIndex I) (flipIndex I) = M.submatrix (flipIndex I) (flipIndex I) +
      vecMulVec (axis (last I)) (axis (last I)) := by
  have he (i : Plus I) : (axis (prior I) : Plus I → R) (flipIndex I i)=axis (last I) i := by
    rcases i with (i|i)|i <;> simp [axis,last,prior,flipIndex,flipLocal]
  ext i j
  change M (flipIndex I i) (flipIndex I j) + (axis (prior I) : Plus I → R) (flipIndex I i) * axis (prior I) (flipIndex I j) = M (flipIndex I i) (flipIndex I j) + axis (last I) i * axis (last I) j
  rw [he,he]

theorem prior_minor {d : Datum I R} {e : Datum (Plus I) R}
    {B : Matrix I (Fin 2) R} {F : Matrix (Fin 2) I R}
    {H : Matrix (Fin 2) (Fin 2) R} (he : e.M=twice d.M B F H)
    [IsDomain R] :
    e.denominator (axis (prior I)) (axis (prior I))=d.denominator (B.col 1) (F 1) := by
  have hz := singular_of_cycle e.hy e.hn
  rw [←det_submatrix_equiv_self (flipIndex I) e.M,he,flip_cone] at hz
  change (e.M+vecMulVec (axis (prior I)) (axis (prior I))).det=_
  rw [←det_submatrix_equiv_self (flipIndex I),flip_repair,he,flip_cone,
    last,last_minor _ _ _ _ hz,strict_det _ _ _ (singular_of_cycle d.hy d.hn)]
  rfl

end DotsCurve.Switch.Cone
#print axioms DotsCurve.Switch.Cone.prior_minor

/-! CP246c. Pulling integrality backwards along the doubled cone,
with differing free sizes and with only a one-sided factorization.
No comparison of tensor determinants is an input. -/
noncomputable section
namespace DotsCurve.Switch.Cone
open Matrix Center Datum Inert
open scoped Classical
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    {d : Datum I R} {e : Datum (Plus I) R}
    {B : Matrix I (Fin 2) R} {F : Matrix (Fin 2) I R}
    {H : Matrix (Fin 2) (Fin 2) R} {J : Matrix I I R} {ε : R}

omit [DecidableEq I] in
theorem old_num (adj : Adjunction d.M B F J) (hg : d.g=J *ᵥ d.y)
    (i : Fin 2) : d.numerator (B.col i) (F i) = ((F *ᵥ d.y) i)^2 := by
  have he : d.g ⬝ᵥ B.col i = (F *ᵥ d.y) i := by
    rw [hg,←(adj.cycle d.hy).2]
    rfl
  rw [numerator,he,pow_two];rfl

theorem new_num (hg : e.g=liftDual ε J *ᵥ e.y) (i : Plus I)
    (hi : i=prior I ∨ i=last I) :
    e.numerator (axis i) (axis i)= -ε*(e.y i)^2 := by
  have h : liftDual ε J *ᵥ e.y=join (J *ᵥ top e.y) ((-ε) • bot e.y) := by
    rw [←join_parts e.y,liftDual_join,top_join,bot_join]
  rw [numerator,axis,dotProduct_single,single_dotProduct,one_mul,mul_one,hg,h,pow_two,←mul_assoc]
  rcases hi with rfl|rfl <;> rfl

variable [IsDomain R] [ValuationRing R]

theorem integral (hM : e.M=twice d.M B F H)
    (adj : Adjunction d.M B F J)
    (hg : d.g=J *ᵥ d.y) (hg' : e.g=liftDual ε J *ᵥ e.y) (hu : IsUnit ε)
    (hn : F *ᵥ d.y≠0) (hf : Factors (bot e.y) (F *ᵥ d.y))
    (he : e.Integral) : d.Integral := by
  have ho : bot e.y ⬝ᵥ (F *ᵥ d.y)=0 := by
    rw [dotProduct_comm]
    exact adj.orthogonal (v:=e.y) (H:=H) (hM ▸ e.hy) d.hy
  have key (i : Fin 2) (j : Plus I) (hj : j=prior I ∨ j=last I)
      (hd : e.denominator (axis j) (axis j)=d.denominator (B.col i) (F i))
      (hk : e.y j∣(F *ᵥ d.y) i) (hn' : (F *ᵥ d.y) i≠0) :
      d.Integral := by
    have ht := he.test (axis j) (axis j)
    rw [hd,new_num hg' j hj] at ht
    exact d.integral_of_test (v:=B.col i) (k:=F i)
      (by rw [old_num adj hg];exact pow_ne_zero _ hn')
      (by rw [old_num adj hg]; exact (hu.neg.dvd_mul_left.mp ht).trans (pow_dvd_pow_of_dvd hk _))
  by_cases h₀ : (F *ᵥ d.y) 0=0
  · refine key 1 (prior I) (.inl rfl) (prior_minor hM) (hf.cross_one ho) ?_
    intro h₁
    apply hn
    ext i
    fin_cases i
    · exact h₀
    · exact h₁
  · exact key 0 (last I) (.inr rfl) (twice_minor hM) (hf.cross_zero ho) h₀

end DotsCurve.Switch.Cone
#print axioms DotsCurve.Switch.Cone.integral

/-! CP246d. Construct the successor datum in the actual twice-enlarged
index type. Hypotheses on the cochain square and on the new cycle
are kept separate from the comparison of its weighted local values. -/
noncomputable section
namespace DotsCurve.Switch.Cone
open Matrix Center Datum Inert IsLocalRing
open scoped Classical
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] [IsDomain R]
    [ValuationRing R] {d : Datum I R}
    {B : Matrix I (Fin 2) R} {F K : Matrix (Fin 2) I R}
    {H : Matrix (Fin 2) (Fin 2) R} {J : Matrix I I R} {ε : R}

omit [DecidableEq I] [IsDomain R] [ValuationRing R] in
theorem Paired.left {M : Matrix I I R} (h : Paired ε M J)
    {v : I → R} (hv : M *ᵥ v=0) :
    (J *ᵥ v) ᵥ* M=0 := by
  rw [←mulVec_transpose,mulVec_mulVec,h.chain,←mulVec_mulVec,hv,mulVec_zero]

theorem successor (h : Paired ε d.M J) (he : ε*ε=1) (hg : d.g=J *ᵥ d.y)
    (hk : Bᵀ * J=F + K*d.M)
    (hh : ∀ s t : Fin 2 → R, ((H-K*B) *ᵥ s) ⬝ᵥ t = ε*(s ⬝ᵥ ((H-K*B) *ᵥ t)))
    {x : I → R} {t : Fin 2 → R}
    (hp : d.M *ᵥ x+B *ᵥ t=0) (hq : F *ᵥ x=H *ᵥ t)
    (hn : F *ᵥ d.y≠0) (ht : Factors t (F *ᵥ d.y))
    (hs : Function.Surjective (finiteEval (d.M.map (residue R)) (F.map (residue R)))) :
    ∃ e : Datum (Plus I) R,
      e.M=twice d.M B (Bᵀ * J) (H-K*B) ∧ e.y=join x t ∧
      e.g=liftDual ε J *ᵥ e.y ∧ Paired ε e.M (liftDual ε J) ∧
      e.excess+2=d.excess ∧ (e.Integral → d.Integral) := by
  have ha := h.enlarge he hh B
  have hy := rectify hk hp hq
  have ht' : t≠0 := by
    intro hz
    obtain ⟨A,hA⟩ := ht
    apply hn
    rw [←hA,hz,mulVec_zero]
  let e : Datum (Plus I) R :=
    ⟨_,join x t,liftDual ε J *ᵥ join x t,hy,ha.left hy,
      fun hz => ht' ((joined_zero ..).mp hz).2⟩
  have hv : (Bᵀ * J) *ᵥ d.y=F *ᵥ d.y := by
    rw [hk,add_mulVec,←mulVec_mulVec,d.hy,mulVec_zero,add_zero]
  refine ⟨e,rfl,rfl,rfl,ha,?_,?_⟩
  · let ρ := residue R
    have hf : Function.Surjective (finiteEval (d.M.map ρ) ((Bᵀ * J).map ρ)) := by
      intro v
      obtain ⟨z,hz⟩ := hs v
      refine ⟨z,?_⟩
      change (Bᵀ * J).map ρ *ᵥ z.val=v
      have hr : d.M.map ρ *ᵥ z.val=0 := z.property
      rw [hk,Matrix.map_add ρ (map_add ρ),Matrix.map_mul,add_mulVec,
        ←mulVec_mulVec,hr,mulVec_zero,add_zero]
      exact hz
    change Module.finrank (ResidueField R) (Matrix.toLin'
      ((twice d.M B (Bᵀ * J) (H-K*B)).map ρ)).ker+2=d.excess
    rw [map_twice]
    exact cone_drop ((h.adjoint B).residue ρ) hf _
  · exact integral (H:=H-K*B) (d:=d) (e:=e) rfl (h.adjoint B) hg rfl
      (isUnit_of_dvd_one ⟨ε,he.symm⟩) (hv.symm ▸ hn) (by
        change Factors (bot (join x t)) _
        rw [bot_join,hv];exact ht)

end DotsCurve.Switch.Cone
#print axioms DotsCurve.Switch.Cone.successor
