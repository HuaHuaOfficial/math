import DotsCrossMDescent
import DotsCube

/-! Products of commuting inert orbit operators; the purely combinatorial Place, Distribution and indices are unchanged. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace DotsLift.CrossPrime.Triad
open AstraSelmer (Ω Γ ι Quad)
open G5.AstraTate G5.AstraShear DotsCurve.TateImage DotsCurve.Center Filter Finset
open scoped Classical Topology
open DotsCurve.Derivative (Place Distribution indices)
variable {α β : ℚ} {χ : Quad ℚ} {U : Axes (Geom α β)} {τ : Γ ℚ}
    {X Y P Q A : Geom α β} {n ℓ : ℕ} {g h : cutGroup χ}

theorem AbelianAt.commute (hp : AbelianAt χ P) (g h : cutGroup χ) :
    move α β g (move α β h P)=move α β h (move α β g P) := by
  have hN : DotsCurve.TateImage.word g h ∈ (commutator (cutGroup χ)).topologicalClosure :=
    (commutator (cutGroup χ)).le_topologicalClosure (word_mem g h)
  have hh := (hp.transport (h*g)) _ hN
  rw [←move_mul,DotsCurve.TateImage.word,inv_mul_cancel_right] at hh
  rw [←move_mul,←move_mul,hh]

theorem AbelianAt.comm_diff (hp : AbelianAt χ P) (g h : cutGroup χ) (r : ℕ) :
    move α β g (diffPoint h r P)=diffPoint h r (move α β g P) := by
  rw [diffPoint,diffPoint,map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_nsmul,hp.commute g]

def diffMap (g : cutGroup χ) (r : ℕ) (α β : ℚ) : End (Geom α β) where
  toFun := diffPoint g r
  map_zero' := by simp [diffPoint]
  map_add' x y := by simp [diffPoint,smul_add,sum_add_distrib]

theorem AbelianAt.interchange (hp : AbelianAt χ P)
    (g h : cutGroup χ) (r s : ℕ) :
    diffPoint g r (diffPoint h s P)=diffPoint h s (diffPoint g r P) := by
  change (∑ j ∈ range r, j • move α β (g^j) (diffPoint h s P)) =
    diffMap h s α β (∑ j ∈ range r, j • move α β (g^j) P)
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_nsmul,hp.comm_diff];rfl

theorem Corrects.apply_diff (hp : AbelianAt χ P) (ha : Corrects P n g A)
    (h : cutGroup χ) (r : ℕ) :
    Corrects (diffPoint h r P) n g (diffPoint h r A) := by
  refine ⟨ha.1.derivative h r,?_⟩
  rw [hp.comm_diff]
  exact (map_nsmul (diffMap h r α β) (2^n) A).symm.trans (by rw [ha.2,map_sub];rfl)

def correctable (χ : Quad ℚ) (P : Geom α β) (n : ℕ) : Subgroup (cutGroup χ) where
  carrier := {a | ∃ B, Corrects P n a B}
  one_mem' := ⟨0,corrects_of_fixed (move_one P) n⟩
  mul_mem' := by
    rintro g h ⟨A,hA⟩ ⟨B,hB⟩
    exact ⟨_,hA.mul hB⟩
  inv_mem' := by
    rintro g ⟨A,hA⟩
    refine ⟨-move α β (g⁻¹) A,?_,?_⟩
    · intro a ha
      rw [map_neg,(hA.1.transport _) a ha]
    · rw [smul_neg,←map_nsmul,hA.2,map_sub,←move_mul,inv_mul_cancel,move_one,neg_sub]

def product (l : List (Place χ)) (Y : Geom α β) : Geom α β := match l with
  | [] => Y
  | a::t => diffPoint a.inertia (a.q+1) (product t Y)

theorem AbelianAt.product (hp : AbelianAt χ P) (l : List (Place χ)) :
    AbelianAt χ (Triad.product l P) := by
  induction l with
  | nil => exact hp
  | cons a l ih => exact ih.derivative _ _

theorem AbelianAt.product_move (hp : AbelianAt χ P) (l : List (Place χ)) (g : cutGroup χ) :
    move α β g (Triad.product l P)=Triad.product l (move α β g P) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Triad.product,Triad.product,(hp.product l).comm_diff,ih]

theorem AbelianAt.product_diff (hp : AbelianAt χ P)
    (l : List (Place χ)) (g : cutGroup χ) (r : ℕ) :
    diffPoint g r (Triad.product l P)=Triad.product l (diffPoint g r P) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Triad.product,Triad.product,(hp.product l).interchange,ih]

theorem Corrects.product (hp : AbelianAt χ P) (ha : Corrects P n g A) (l : List (Place χ)) :
    Corrects (Triad.product l P) n g (Triad.product l A) := by
  induction l with
  | nil => exact ha
  | cons a l ih => exact Corrects.apply_diff (hp.product l) ih _ _

theorem product_append (l t : List (Place χ)) (P : Geom α β) :
    product (l++t) P=product l (product t P) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append,product,product,ih]

theorem move_to_front (hp : AbelianAt χ P) {l : List (Place χ)} {a : Place χ} (ha : a ∈ l) :
    ∃ t : List (Place χ), product l P=product t (diffPoint a.inertia (a.q+1) P) ∧
      product l P=diffPoint a.inertia (a.q+1) (product t P) := by
  obtain ⟨b,c,rfl⟩ := List.append_of_mem ha
  refine ⟨b++c,?_,?_⟩
  · rw [product_append,product_append,product,hp.product_diff]
  · rw [product_append,product_append,product,(hp.product c).product_diff]

variable {N : Type*}
    {v : N → Place χ}

theorem AbelianAt.permute {X : Geom α β} (h : AbelianAt χ X)
    {l t : List (Place χ)} (e : l.Perm t) : Triad.product l X = Triad.product t X := by
  induction e with
  | nil => rfl
  | cons j _ ih => rw [Triad.product,Triad.product,ih]
  | swap i j l => exact (h.product l).interchange _ _ _ _
  | trans _ _ hx hy => exact hx.trans hy

theorem derived_insert {X : Geom α β} (h : AbelianAt χ X) {s : Finset N}
    {i : N} (hi : i∉s) :
    product (indices v (insert i s)) X =
      diffPoint (v i).inertia ((v i).q+1) (product (indices v s) X) := by
  exact h.permute ((Finset.toList_insert hi).map v)

def derived (v : N → Place χ) (P : Finset N → Geom α β) (s : Finset N) :=
  product (indices v s) (P s)

end DotsLift.CrossPrime.Triad

#print axioms DotsLift.CrossPrime.Triad.AbelianAt.commute
#print axioms DotsLift.CrossPrime.Triad.Corrects.product
#print axioms DotsLift.CrossPrime.Triad.move_to_front
#print axioms DotsLift.CrossPrime.Triad.derived_insert
#print axioms DotsLift.CrossPrime.Triad.derived
