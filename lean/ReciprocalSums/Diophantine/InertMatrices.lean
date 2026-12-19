import ReciprocalSums.DyadicPlaces.Graph

/-! Two simultaneous integral matrices for the full inertia
and Frobenius relation, on this one curve at this one place. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Inert
open ReciprocalSums.TateModule Evaluation Matrix
open scoped Classical

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {F : H →+ H} {a : ℕ} {r s : ℤ} {f : G →+ H}
    {v w : V ℤ} {U : Axes G}

def both (f : G →+ H) : (G × G) →+ (H × H) where
  toFun p := (f p.1,f p.2)
  map_zero' := by simp
  map_add' := by simp

def paired (a : ℕ) (R : AddSubgroup (H × H)) (f : G →+ H) :
    AddSubgroup (G × G) := tors (G × G) (2^a) ⊓ R.comap (both f)

def scaleRight (n : ℕ) : G × G →+ G × G where
  toFun p := (p.1,n • p.2)
  map_zero' := by simp
  map_add' := by simp [smul_add]

def scaleLeft (n : ℕ) : G × G →+ G × G where
  toFun p := (p.2,n • p.1)
  map_zero' := by simp
  map_add' := by simp [smul_add]

theorem Analyzer.graphs (h : Analyzer F a r s) (hf : Specializes f) :
    Single ((paired a (related F a r s) f).map (scaleRight 2)) ∧
    Single ((paired a (related F a r s) f).map (scaleLeft 8)) := by
  constructor
  · rintro y ⟨⟨x,z⟩,⟨ht,hr⟩,he⟩
    obtain ⟨rfl,rfl⟩ : x=0 ∧ (2:ℕ) • z=y := Prod.mk.inj he
    have hz : (2^a:ℕ) • z=0 := congrArg Prod.snd (in_tors.mp ht)
    apply hf.inj_tors a (by rw [smul_comm,hz,smul_zero])
    rw [map_nsmul]
    exact (h.detect (X:=f 0) (Y:=f z) hr).1 (map_zero f)
  · rintro y ⟨⟨z,x⟩,⟨ht,hr⟩,he⟩
    obtain ⟨rfl,rfl⟩ : x=0 ∧ (8:ℕ) • z=y := Prod.mk.inj he
    have hz : (2^a:ℕ) • z=0 := congrArg Prod.fst (in_tors.mp ht)
    apply hf.inj_tors a (by rw [smul_comm,hz,smul_zero])
    rw [map_nsmul]
    exact (h.detect (X:=f z) (Y:=f 0) hr).2 (map_zero f)

def Reads (U : Axes G) (a : ℕ) (A B : M ℤ) (v w : V ℤ) : Prop :=
  ipoint U a (A *ᵥ v)=(2:ℕ) • ipoint U a w ∧
  ipoint U a (B *ᵥ w)=(8:ℕ) • ipoint U a v

theorem Analyzer.matrices (h : Analyzer F a r s) (hf : Specializes f) (U : Axes G) :
    ∃ A B : M ℤ, ∀ v w : V ℤ,
      (f (ipoint U a v),f (ipoint U a w))∈related F a r s → Reads U a A B v w := by
  obtain ⟨hp,hm⟩ := h.graphs hf
  obtain ⟨A,hA⟩ := hp.matrix U a
  obtain ⟨B,hB⟩ := hm.matrix U a
  refine ⟨A,B,?_⟩
  intro v w hh
  have hx : (ipoint U a v,ipoint U a w)∈paired a (related F a r s) f :=
    ⟨in_tors.mpr (Prod.ext (ipoint_tors U a v) (ipoint_tors U a w)),hh⟩
  exact ⟨hA _ _ ⟨_,hx,rfl⟩,hB _ _ ⟨_,hx,rfl⟩⟩

end ReciprocalSums.EllipticCurves.Inert
