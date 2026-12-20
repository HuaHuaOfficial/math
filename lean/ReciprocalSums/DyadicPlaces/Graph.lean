import ReciprocalSums.Diophantine.InertLocal

/-! Extending a partial additive graph inside a 2-divisible
point group, one controlled dyadic division at a time. Only two
generators will ever be needed; no structure theorem or assumption
on direct summands of finite torsion is used. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Inert
open scoped Classical
variable {G : Type*} [AddCommGroup G]

def push (H : AddSubgroup G) (p : G) (hp : p+p∈H) : AddSubgroup G where
  carrier := {x | x∈H ∨ x-p∈H}
  zero_mem' := Or.inl H.zero_mem
  neg_mem' := by
    rintro x (hx|hx)
    · exact Or.inl (H.neg_mem hx)
    · right
      convert H.sub_mem (H.neg_mem hx) hp using 1
      abel
  add_mem' := by
    rintro x y (hx|hx) (hy|hy)
    · exact Or.inl (H.add_mem hx hy)
    · right
      convert H.add_mem hx hy using 1
      abel
    · right
      convert H.add_mem hx hy using 1
      abel
    · left
      convert H.add_mem (H.add_mem hx hy) hp using 1
      abel

def Single (R : AddSubgroup (G × G)) : Prop := ∀ y : G, (0,y)∈R → y=0

variable {R S : AddSubgroup (G × G)} {x y z : G}

theorem Single.eq (h : Single R) (hy : (x,y)∈R) (hz : (x,z)∈R) :
    y=z := by
  apply sub_eq_zero.mp
  exact h _ (by simpa using R.sub_mem hy hz)

theorem Single.extend_half (h : Single R) (half : ∀ u : G, ∃ v, v+v=u)
    (hx : ∃ y, (x+x,y)∈R) :
    ∃ S : AddSubgroup (G × G), R≤S ∧ Single S ∧ ∃ y, (x,y)∈S := by
  by_cases he : ∃ y, (x,y)∈R
  · exact ⟨R,le_rfl,h,he⟩
  obtain ⟨z,hz⟩ := hx
  obtain ⟨y,rfl⟩ := half z
  let p := (x,y)
  let T := push R p hz
  refine ⟨T,fun _ ha => Or.inl ha,?_,y,Or.inr (show p-p∈R by rw [sub_self];exact R.zero_mem)⟩
  rintro z (hz|hz)
  · exact h z hz
  · exfalso
    apply he
    refine ⟨y-z,?_⟩
    simpa [p] using R.neg_mem hz

theorem Single.extend (h : Single R) (half : ∀ u : G, ∃ v, v+v=u)
    {n : ℕ} (hx : ∃ y, ((2^n:ℕ) • x,y)∈R) :
    ∃ S : AddSubgroup (G × G), R≤S ∧ Single S ∧ ∃ y, (x,y)∈S := by
  induction n generalizing x with
  | zero => exact ⟨R,le_rfl,h,by simpa using hx⟩
  | succ n ih =>
    rw [pow_succ,←smul_smul,two_smul] at hx
    obtain ⟨S,hS,hs,hx⟩ := ih hx
    obtain ⟨T,hT,ht,hx⟩ := hs.extend_half half hx
    exact ⟨T,hS.trans hT,ht,hx⟩

end ReciprocalSums.EllipticCurves.Inert

/-! The two actual compatible generators then give a single
integral matrix, independent of every solution and weight. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Inert
open ReciprocalSums.TateModule Evaluation Matrix
open scoped Classical

variable {G : Type*} [AddCommGroup G] {R : AddSubgroup (G × G)}
    {U : Axes G} {n : ℕ} {v w : V ℤ} {x y : G}

def ipoint (U : Axes G) (n : ℕ) (v : V ℤ) := combine U n (v 0) (v 1)

theorem ipoint_tors (U : Axes G) (n : ℕ) (v : V ℤ) :
    (2^n:ℕ) • ipoint U n v=0 := by
  rw [←Nat.cast_smul_eq_nsmul ℤ,Nat.cast_pow,Nat.cast_ofNat,ipoint,combine,smul_add,
    smul_comm (2^n:ℤ),smul_comm (2^n:ℤ),kill,kill,smul_zero,smul_zero,zero_add]

theorem ipoint_zsmul (U : Axes G) (n : ℕ) (r : ℤ) (v : V ℤ) :
    ipoint U n (r • v)=r • ipoint U n v := combine_mul U n r (v 0) (v 1)

theorem Single.onTower (h : Single R) (T : Tower G) (n : ℕ)
    (half : ∀ x : G, ∃ y, y+y=x) :
    ∃ S : AddSubgroup (G × G), R≤S ∧ Single S ∧ ∃ y, (T.point n,y)∈S := by
  apply h.extend half (n:=n)
  refine ⟨0,?_⟩
  rw [←Nat.cast_smul_eq_nsmul ℤ,Nat.cast_pow,Nat.cast_ofNat,kill]
  exact R.zero_mem

theorem Single.get (h : Single R) (U : Axes G)
    (hxy : (x,y)∈R) (hx : (2^n:ℤ) • x=0) :
    ∃ c d : ℤ, (x,combine U n c d) ∈ R := by
  have hy : (2^n:ℤ) • y=0 :=
    h _ (by rw [←hx]; exact R.zsmul_mem hxy (2^n:ℤ))
  obtain ⟨c,d,hc⟩ := coordinates U n hy
  exact ⟨c,d,by rw [hc];exact hxy⟩

theorem Single.matrix (h : Single R) (U : Axes G) (n : ℕ) :
    ∃ A : M ℤ, ∀ v : V ℤ, ∀ y, (ipoint U n v,y)∈R →
      ipoint U n (A *ᵥ v)=y := by
  obtain ⟨S,hs,hS,y,hy⟩ := h.onTower U.P n U.span.half
  obtain ⟨T,ht,hT,z,hz⟩ := hS.onTower U.Q n U.span.half
  obtain ⟨a,b,hp⟩ := hT.get U (ht hy) (kill U.P n)
  obtain ⟨c,d,hq⟩ := hT.get U hz (kill U.Q n)
  refine ⟨!![a,c;b,d],?_⟩
  intro v y he
  apply hT.eq _ (ht (hs he))
  have hm : ipoint U n (!![a,c;b,d] *ᵥ v)=
      (v 0) • combine U n a b + (v 1) • combine U n c d := by
    simp only [ipoint,mulVec,dotProduct,Fin.sum_univ_two]
    change combine U n (a*v 0+c*v 1) (b*v 0+d*v 1)=_
    rw [mul_comm a,mul_comm c,mul_comm b,mul_comm d,combine_add,combine_mul,combine_mul]
  rw [hm]
  exact T.add_mem (T.zsmul_mem hp (v 0)) (T.zsmul_mem hq (v 1))

end ReciprocalSums.EllipticCurves.Inert
