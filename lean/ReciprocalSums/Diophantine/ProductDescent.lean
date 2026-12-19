import ReciprocalSums.KummerTheory.Descent

/-! Any finite product of inert derivatives, not just one
generator. The CM norm relations are explicit hypotheses. Relative
descent is a conclusion; there is no Kummer descent hypothesis. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Derivative
open ReciprocalSums.Selmer Center ReciprocalSums.TateModule ReciprocalSums.Shear TateImage Finset
open scoped Classical

variable {m : ℚ} {χ : Quad ℚ} {U : Axes (Geom m)} {τ : Γ ℚ}
    {X Y P Q A : Geom m} {n ℓ : ℕ} {g h : cutGroup χ}

theorem AbelianAt.commute (hp : AbelianAt χ P) (g h : cutGroup χ) :
    move m g (move m h P)=move m h (move m g P) := by
  have hN : TateImage.word g h ∈ (commutator (cutGroup χ)).topologicalClosure :=
    (commutator (cutGroup χ)).le_topologicalClosure (word_mem g h)
  have hh := (hp.transport (h*g)) _ hN
  rw [←move_mul,TateImage.word,inv_mul_cancel_right] at hh
  rw [←move_mul,←move_mul,hh]

theorem AbelianAt.comm_diff (hp : AbelianAt χ P) (g h : cutGroup χ) (r : ℕ) :
    move m g (diffPoint h r P)=diffPoint h r (move m g P) := by
  rw [diffPoint,diffPoint,map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_nsmul,hp.commute g]

def diffMap (g : cutGroup χ) (r : ℕ) (m : ℚ) : End (Geom m) where
  toFun := diffPoint g r
  map_zero' := by simp [diffPoint]
  map_add' x y := by simp [diffPoint,smul_add,sum_add_distrib]

theorem AbelianAt.interchange (hp : AbelianAt χ P)
    (g h : cutGroup χ) (r s : ℕ) :
    diffPoint g r (diffPoint h s P)=diffPoint h s (diffPoint g r P) := by
  change (∑ j ∈ range r, j • move m (g^j) (diffPoint h s P)) =
    diffMap h s m (∑ j ∈ range r, j • move m (g^j) P)
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_nsmul,hp.comm_diff];rfl

theorem Corrects.apply_diff (hp : AbelianAt χ P) (ha : Corrects P n g A)
    (h : cutGroup χ) (r : ℕ) :
    Corrects (diffPoint h r P) n g (diffPoint h r A) := by
  refine ⟨ha.1.derivative h r,?_⟩
  rw [hp.comm_diff]
  exact (map_nsmul (diffMap h r m) (2^n) A).symm.trans (by rw [ha.2,map_sub];rfl)

def correctable (χ : Quad ℚ) (P : Geom m) (n : ℕ) : Subgroup (cutGroup χ) where
  carrier := {a | ∃ B, Corrects P n a B}
  one_mem' := ⟨0,corrects_of_fixed (move_one P) n⟩
  mul_mem' := by
    rintro g h ⟨A,hA⟩ ⟨B,hB⟩
    exact ⟨_,hA.mul hB⟩
  inv_mem' := by
    rintro g ⟨A,hA⟩
    refine ⟨-move m (g⁻¹) A,?_,?_⟩
    · intro a ha
      rw [map_neg,(hA.1.transport _) a ha]
    · rw [smul_neg,←map_nsmul,hA.2,map_sub,←move_mul,inv_mul_cancel,move_one,neg_sub]

structure Place (χ : Quad ℚ) where
  q : ℕ
  inertia : cutGroup χ
  frob : Γ ℚ

def product (l : List (Place χ)) (Y : Geom m) : Geom m := match l with
  | [] => Y
  | a::t => diffPoint a.inertia (a.q+1) (product t Y)

theorem AbelianAt.product (hp : AbelianAt χ P) (l : List (Place χ)) :
    AbelianAt χ (Derivative.product l P) := by
  induction l with
  | nil => exact hp
  | cons a l ih => exact ih.derivative _ _

theorem AbelianAt.product_move (hp : AbelianAt χ P) (l : List (Place χ)) (g : cutGroup χ) :
    move m g (Derivative.product l P)=Derivative.product l (move m g P) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Derivative.product,Derivative.product,(hp.product l).comm_diff,ih]

theorem AbelianAt.product_diff (hp : AbelianAt χ P)
    (l : List (Place χ)) (g : cutGroup χ) (r : ℕ) :
    diffPoint g r (Derivative.product l P)=Derivative.product l (diffPoint g r P) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Derivative.product,Derivative.product,(hp.product l).interchange,ih]

theorem Corrects.product (hp : AbelianAt χ P) (ha : Corrects P n g A) (l : List (Place χ)) :
    Corrects (Derivative.product l P) n g (Derivative.product l A) := by
  induction l with
  | nil => exact ha
  | cons a l ih => exact Corrects.apply_diff (hp.product l) ih _ _

theorem product_append (l t : List (Place χ)) (P : Geom m) :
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

theorem divide_point {K : ℕ} {ε : ℚ} (s : Sample K ε m) (P : Geom m) (n : ℕ) :
    ∃ Q : Geom m, (2^n:ℕ) • Q=P := by
  induction n with
  | zero => exact ⟨P,by simp⟩
  | succ n ih =>
    obtain ⟨R,hR⟩ := ih
    obtain ⟨Q,hQ⟩ := (sample_frame s).half R
    exact ⟨Q,by rw [pow_succ,←smul_smul,two_smul,hQ,hR]⟩

theorem product_descent {K : ℕ} {ε : ℚ} (s : Sample K ε m)
    (d : Base m U χ τ) {p : ℕ} {G : Type*} [CommMonoid G] [TopologicalSpace G] [T1Space G]
    (θ : cutGroup χ →* G) (hc : Continuous θ) (L : Subgroup (cutGroup χ))
    (l : List (Place χ))
    (gen : L ≤ Subgroup.closure ((θ.ker : Set (cutGroup χ)) ∪ {g | ∃ a ∈ l, a.inertia=g}))
    (hu : ∀ g ∈ θ.ker, move m g Y=Y)
    (aux : ∀ a ∈ l, ∃ b, Counted U χ τ p n b a.q a.frob)
    (per : ∀ a ∈ l, move m (a.inertia^(a.q+1)) Y=Y)
    (norm : ∀ a, ∀ ha : a ∈ l, ∃ X : Geom m, AbelianAt χ X ∧
      letI : Fact a.q.Prime := ⟨(aux a ha).choose_spec.prime⟩
      orbitTrace a.inertia (a.q+1) Y=pointTrace m a.q • X) :
    ∃ (Q : Geom m) (z : L → Geom m), Descent (product l Y) Q n L z := by
  have hY := abelian_of_character θ hc hu
  have ht : L ≤ correctable χ (product l Y) n := by
    apply gen.trans
    rw [Subgroup.closure_le]
    rintro g (hg|⟨a,ha,rfl⟩)
    · exact ⟨0,corrects_of_fixed ((hY.product_move l g).trans (by rw [hu g hg])) n⟩
    obtain ⟨X,hX,htr⟩ := norm a ha
    obtain ⟨A,hA⟩ := counted_correction (aux a ha).choose_spec hX hY (per a ha) htr
    obtain ⟨t,he,-⟩ := move_to_front hY ha
    rw [he]
    exact ⟨_,Corrects.product (hY.derivative _ _) hA t⟩
  obtain ⟨Q,hQ⟩ := divide_point s (product l Y) n
  exact ⟨Q,descend d hQ (fun g => ht g.property)⟩

end ReciprocalSums.EllipticCurves.Derivative
