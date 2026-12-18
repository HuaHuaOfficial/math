import DotsSwitchPivot

/-! CP222a. Determinant comparison in the actual doubled mapping
cone. Its size is not required to agree with the finite model. -/
noncomputable section
namespace DotsCurve.Switch.Cone
open Matrix Center Datum
open scoped Classical
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

abbrev Plus (I : Type*) := (I ⊕ Unit) ⊕ Unit
abbrev last (I : Type*) : Plus I := Sum.inr ()

def twice (D : Matrix I I R) (B : Matrix I (Fin 2) R)
    (F : Matrix (Fin 2) I R) (H : Matrix (Fin 2) (Fin 2) R) : Matrix (Plus I) (Plus I) R :=
  strict (strict D (B.col 0) (F 0) (H 0 0))
    (Sum.elim (B.col 1) (fun _ => H 0 1))
    (Sum.elim (F 1) (fun _ => -H 1 0)) (H 1 1)

theorem last_minor (D : Matrix I I R) (a b : I → R) (c : R)
    (hD : (strict D a b c).det=0) :
    (strict D a b c + vecMulVec (axis (Sum.inr () : I ⊕ Unit)) (axis (Sum.inr () : I ⊕ Unit))).det = D.det := by
  let A := strict D a b c
  let C := fromBlocks D (replicateCol Unit a) (0 : Matrix Unit I R)
    (1 : Matrix Unit Unit R)
  let t : I ⊕ Unit := .inr ()
  have he : A + vecMulVec (axis t) (axis t) = A.updateRow t (A t + C t) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [A,C,t,strict,Matrix.updateRow_apply,axis,vecMulVec]
  have hC : A.updateRow t (C t) = C := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [t,A,C,strict,Matrix.updateRow_apply]
  change (A + vecMulVec (axis t) (axis t)).det=_
  change A.det=0 at hD
  rw [he,det_updateRow_add,Matrix.updateRow_eq_self,hC,hD,zero_add]
  exact (det_fromBlocks_zero₂₁ ..).trans (by simp)

theorem twice_minor {d : Datum I R} {e : Datum (Plus I) R}
    {B : Matrix I (Fin 2) R} {F : Matrix (Fin 2) I R}
    {H : Matrix (Fin 2) (Fin 2) R} (he : e.M=twice d.M B F H)
    [IsDomain R] :
    e.denominator (axis (last I)) (axis (last I))=d.denominator (B.col 0) (F 0) := by
  have hz := singular_of_cycle e.hy e.hn
  rw [he,twice] at hz
  rw [denominator,he,twice,last,last_minor _ _ _ _ hz,
    strict_det _ _ _ (singular_of_cycle d.hy d.hn)]
  rfl

end DotsCurve.Switch.Cone
#print axioms DotsCurve.Switch.Cone.twice_minor

/-! CP222b. The augmented differential acts by
(x,t) ↦ (D x + B t, −F x + H t), including the local correction H.
The comparison survives every residue map. -/
noncomputable section
namespace DotsCurve.Switch.Cone
open Matrix Center
open scoped Classical
variable {I R S : Type*}

def join (x : I → R) (t : Fin 2 → R) : Plus I → R :=
  Sum.elim (Sum.elim x (fun _ => t 0)) (fun _ => t 1)
def top (v : Plus I → R) : I → R := fun i => v (.inl (.inl i))
def bot (v : Plus I → R) : Fin 2 → R := ![v (.inl (.inr ())),v (.inr ())]

@[simp] theorem top_join (x : I → R) (t : Fin 2 → R) : top (join x t) = x := rfl
@[simp] theorem bot_join (x : I → R) (t : Fin 2 → R) : bot (join x t) = t := by
  ext a
  fin_cases a <;> rfl
@[simp] theorem join_parts (v : Plus I → R) : join (top v) (bot v)=v := by
  ext i
  rcases i with (i|i)|i <;> rfl

variable [CommRing R] [CommRing S]

theorem joined_zero (x : I → R) (t : Fin 2 → R) : join x t=0 ↔ x=0 ∧ t=0 := by
  constructor
  · intro h
    exact ⟨congrArg top h,(bot_join x t).symm.trans (by rw [h];ext i;fin_cases i <;> rfl)⟩
  · rintro ⟨rfl,rfl⟩
    ext i
    rcases i with (i|i)|i <;> rfl

variable {D : Matrix I I R} {B : Matrix I (Fin 2) R}
    {F : Matrix (Fin 2) I R} {H : Matrix (Fin 2) (Fin 2) R}

theorem map_twice (π : R →+* S) :
    (twice D B F H).map π = twice (D.map π) (B.map π) (F.map π) (H.map π) := by
  ext i j
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    simp [twice,strict]

variable [Fintype I]

theorem twice_join (x : I → R) (t : Fin 2 → R) :
    twice D B F H *ᵥ join x t =
      join (D *ᵥ x + B *ᵥ t) (-(F *ᵥ x) + H *ᵥ t) := by
  ext i
  rcases i with (i|i)|i <;>
    simp [twice,strict,join,mulVec,dotProduct,Fin.sum_univ_two,add_assoc]
  abel

theorem twice_zero (v : Plus I → R) :
    twice D B F H *ᵥ v=0 ↔
      D *ᵥ top v + B *ᵥ bot v=0 ∧ -(F *ᵥ top v) + H *ᵥ bot v=0 := by
  conv => lhs;lhs;rhs;rw [←join_parts v]
  rw [twice_join,joined_zero]

end DotsCurve.Switch.Cone
#print axioms DotsCurve.Switch.Cone.twice_zero

/-! CP222c. A chain map into the shifted dual and a local
adjunction *up to homotopy* imply reciprocity on every fiber.
No annihilation property is assumed for the new kernel. -/
noncomputable section
namespace DotsCurve.Switch.Cone
open Matrix
open scoped Classical
variable {I R S : Type*} [Fintype I] [CommRing R] [CommRing S]
    {D J L : Matrix I I R} {B : Matrix I (Fin 2) R}
    {F K : Matrix (Fin 2) I R} {H : Matrix (Fin 2) (Fin 2) R}

structure Adjunction (D : Matrix I I R) (B : Matrix I (Fin 2) R)
    (F : Matrix (Fin 2) I R) (J : Matrix I I R) : Prop where
  chain : ∃ L : Matrix I I R, Dᵀ * J = L * D
  homotopy : ∃ K : Matrix (Fin 2) I R, Bᵀ * J = F + K * D

theorem Adjunction.residue (h : Adjunction D B F J) (π : R →+* S) :
    Adjunction (D.map π) (B.map π) (F.map π) (J.map π) := by
  obtain ⟨⟨L,hL⟩,⟨K,hK⟩⟩ := h
  constructor
  · refine ⟨L.map π,?_⟩
    simpa only [Matrix.map_mul,Matrix.transpose_map] using
      congrArg (fun M => M.map π) hL
  · refine ⟨K.map π,?_⟩
    simpa only [Matrix.map_mul,Matrix.transpose_map,Matrix.map_add π (map_add π)] using
      congrArg (fun M => M.map π) hK

theorem Adjunction.cycle (h : Adjunction D B F J) {y : I → R} (hy : D *ᵥ y=0) :
    (J *ᵥ y) ᵥ* D=0 ∧ (J *ᵥ y) ᵥ* B=F *ᵥ y := by
  obtain ⟨⟨L,hL⟩,⟨K,hK⟩⟩ := h
  constructor
  · rw [←mulVec_transpose,mulVec_mulVec,hL,←mulVec_mulVec,hy,mulVec_zero]
  · rw [←mulVec_transpose,mulVec_mulVec,hK,add_mulVec,←mulVec_mulVec,hy,mulVec_zero,add_zero]

theorem Adjunction.orthogonal (h : Adjunction D B F J)
    {v : Plus I → R} (hv : twice D B F H *ᵥ v=0)
    {y : I → R} (hy : D *ᵥ y=0) : (F *ᵥ y) ⬝ᵥ bot v=0 := by
  obtain ⟨hd,hf⟩ := h.cycle hy
  have hh := congrArg (fun x => (J *ᵥ y) ⬝ᵥ x) (twice_zero v |>.mp hv).1
  rw [dotProduct_add,dotProduct_mulVec,dotProduct_mulVec,hd,hf,zero_dotProduct,
    zero_add,dotProduct_zero] at hh
  exact hh

end DotsCurve.Switch.Cone
#print axioms DotsCurve.Switch.Cone.Adjunction.residue
#print axioms DotsCurve.Switch.Cone.Adjunction.orthogonal

/-! CP222d. On a fiber of full finite evaluation the new kernel is
*canonically* the kernel of finite evaluation on the old cycles.
This drops exactly two dimensions while adding two matrix rows. -/
noncomputable section
namespace DotsCurve.Switch.Cone
open Matrix Module
open scoped Classical
variable {I k : Type*} [Fintype I] [DecidableEq I] [Field k]
    {D J : Matrix I I k} {B : Matrix I (Fin 2) k}
    {F : Matrix (Fin 2) I k} {H : Matrix (Fin 2) (Fin 2) k}

def finiteEval (D : Matrix I I k) (F : Matrix (Fin 2) I k) :
    (Matrix.toLin' D).ker →ₗ[k] (Fin 2 → k) :=
  (Matrix.toLin' F).comp ((Matrix.toLin' D).ker.subtype)

theorem zero_bot (h : Adjunction D B F J)
    (hs : Function.Surjective (finiteEval D F)) {v : Plus I → k}
    (hv : twice D B F H *ᵥ v=0) : bot v=0 := by
  ext i
  obtain ⟨x,hx⟩ := hs (Pi.single i 1)
  have he := h.orthogonal hv (y:=x.val) x.property
  change F *ᵥ x.val = _ at hx
  rw [hx,single_dotProduct,one_mul] at he
  exact he

theorem top_mem (h : Adjunction D B F J)
    (hs : Function.Surjective (finiteEval D F)) {v : Plus I → k}
    (hv : twice D B F H *ᵥ v=0) : D *ᵥ top v=0 ∧ F *ᵥ top v=0 := by
  have hb := zero_bot h hs hv
  rw [twice_zero,hb,mulVec_zero,mulVec_zero,add_zero,add_zero,neg_eq_zero] at hv
  exact hv

def kernelIso (h : Adjunction D B F J)
    (hs : Function.Surjective (finiteEval D F)) :
    (Matrix.toLin' (twice D B F H)).ker ≃ₗ[k] (finiteEval D F).ker where
  toFun z := by
    have hh := top_mem h hs (v:=z.val) (H:=H) z.property
    exact ⟨⟨top z.val,hh.1⟩,hh.2⟩
  invFun x := by
    refine ⟨join x.val.val 0,?_⟩
    have hx : D *ᵥ x.val.val=0 := x.val.property
    have hf : F *ᵥ x.val.val=0 := x.property
    change twice D B F H *ᵥ _=0
    rw [twice_join,hx,hf,neg_zero,mulVec_zero,mulVec_zero,add_zero,add_zero]
    exact (joined_zero _ _).mpr ⟨rfl,rfl⟩
  left_inv z := by
    apply Subtype.ext
    change join (top z.val) 0=z.val
    rw [←zero_bot h hs (H:=H) (v:=z.val) z.property,join_parts]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cone_drop (h : Adjunction D B F J)
    (hs : Function.Surjective (finiteEval D F)) (H : Matrix (Fin 2) (Fin 2) k) :
    finrank k (Matrix.toLin' (twice D B F H)).ker + 2 =
      finrank k (Matrix.toLin' D).ker := by
  have hh := (finiteEval D F).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,
    ←(kernelIso (H:=H) h hs).finrank_eq,add_comm] at hh
  simpa using hh

end DotsCurve.Switch.Cone
#print axioms DotsCurve.Switch.Cone.cone_drop