import DotsSelmerExact

/-! On the actual 2-primary obstruction group. In particular the
finite-group part of the Cassels–Tate argument uses no unverified
identification of the obstruction, no decomposition of symplectic
abelian groups, and no comparison isomorphism as an input. -/
noncomputable section
namespace DotsCurve
open AstraSelmer DotsCover AddCommGroup
open scoped Classical

def twoPrimaryEquiv (A : Type) [AddCommGroup A] :
    (byTwo A).ker ≃+ (byTwo (primaryComponent A 2)).ker where
  toFun x :=
    let y : primaryComponent A 2 := ⟨x.val,mem_primaryComponent.mpr
      ⟨1,by rw [pow_one];exact x.property⟩⟩
    ⟨y,Subtype.ext (show (2:ℕ) • x.val=0 from x.property)⟩
  invFun y := ⟨y.val.val,congrArg Subtype.val (show (2:ℕ) • y.val=0 from y.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem primary_trivial_iff {A : Type} [AddCommGroup A] (hp : TwoPrimary A) :
    Subsingleton A ↔ Subsingleton (byTwo A).ker := by
  constructor
  · exact fun _ => inferInstance
  intro hs
  have hzero (x : A) : x=0 := by
    obtain ⟨n,hn⟩ := hp x
    induction n generalizing x with
    | zero => simpa using hn
    | succ n ih =>
      rw [pow_succ,mul_smul] at hn
      have h : (2:ℕ) • x=0 := ih _ hn
      exact congrArg Subtype.val (hs.elim (⟨x,h⟩ : (byTwo A).ker) 0)
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

variable {m : ℚ}

def actualShaTwoEquiv (m : ℚ) : ShaTwo m ≃+ (byTwo (ShaPrimary m)).ker :=
  (shaTwoEquiv m).trans (twoPrimaryEquiv (Sha m))

theorem sha_primary_iff (m : ℚ) :
    Subsingleton (ShaPrimary m) ↔ Subsingleton (ShaTwo m) := by
  rw [primary_trivial_iff (sha_primary m)]
  exact ⟨fun h => ⟨fun _ _ => (actualShaTwoEquiv m).injective (h.elim _ _)⟩,
    fun h => ⟨fun _ _ => (actualShaTwoEquiv m).symm.injective (h.elim _ _)⟩⟩

theorem sha_primary_iff_rank (hm : m≠0) (hl : m≠1)
    (h8 : Nat.card (Classes m)=8) :
    Subsingleton (ShaPrimary m) ↔ Module.finrank ℤ (Points m)=1 := by
  let _ := Nat.finite_of_card_ne_zero (h8.trans_ne (by decide))
  rw [sha_primary_iff,shaTwo_iff_split hm hl,split_iff_rank hm hl h8]
  exact ⟨fun h => le_antisymm (rank_at_most_one hm hl h8.le) h,fun h => by rw [h];decide⟩

theorem actual_sha_dichotomy {K : ℕ} {ε : ℚ} (s : Sample K ε m) :
    Finite (ShaPrimary m) ∨ Nonempty (ShaPrimary m ≃+ Dyadic) := by
  obtain ⟨-,-,hf,h2,-⟩ := sample_power_control s
  let e := actualShaTwoEquiv m
  let _ := Finite.of_surjective e e.surjective
  exact dyadic_dichotomy (sha_primary m) ((Nat.card_congr e.symm.toEquiv).le.trans h2)

theorem sample_sha_iff {K : ℕ} {ε : ℚ} (s : Sample K ε m) :
    Subsingleton (ShaPrimary m) ↔ HasNegativeX m := by
  rw [sha_primary_iff]
  exact (sample_power_control s).2.2.2.2.symm

theorem actual_perfect_pair {B : Type*} [AddCommGroup B]
    (hm : m≠0) (hl : m≠1) (h8 : Nat.card (Classes m)=8)
    (ha : Finite (ShaPrimary m)) (e : ShaPrimary m →+ ShaPrimary m →+ B)
    (alt : ∀ x, e x x=0) (nd : ∀ x, (∀ y, e x y=0) → x=0) :
    Subsingleton (ShaPrimary m) ∧ Module.finrank ℤ (Points m)=1 := by
  let _ := Nat.finite_of_card_ne_zero (h8.trans_ne (by decide))
  have h2 := (Nat.card_congr (actualShaTwoEquiv m).symm.toEquiv).le.trans
    (actual_two_bound hm hl h8.le)
  have hs := (primary_trivial_iff (sha_primary m)).mpr (alternating_no_lone_two h2 e alt nd)
  exact ⟨hs,(sha_primary_iff_rank hm hl h8).mp hs⟩

end DotsCurve
#print axioms DotsCurve.actualShaTwoEquiv
#print axioms DotsCurve.sha_primary_iff_rank
#print axioms DotsCurve.actual_sha_dichotomy
#print axioms DotsCurve.sample_sha_iff
#print axioms DotsCurve.actual_perfect_pair
