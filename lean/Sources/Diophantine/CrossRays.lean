import DotsCrossMoment
import DotsCrossDistinct

/-! Exact residue counts for an arbitrary primitive pencil, after deletion
of the finitely many non-transverse primes. The quadratic itself need not
be primitive. -/
noncomputable section
open scoped Classical
namespace DotsLift.CrossPeak
open DotsLift.CrossPrime Finset
open AstraLocal (ray onLine ray_onLine ray_ne_zero projective_count)
set_option autoImplicit false
set_option maxHeartbeats 650000

variable (F : Forms 6)

def cut : ℕ := 19 + F.a.natAbs + (disc F).natAbs +
    univ.sup (fun i => univ.sup (fun j => (obstacle F i j).natAbs))

variable {p : ℕ}

theorem cut_low : 19 ≤ cut F := by unfold cut; omega

private theorem avoid_small {d : ℤ} (hn : d ≠ 0) (h : d.natAbs < p) : ¬(p:ℤ)∣d :=
  fun hd => (not_le_of_gt h) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hd))

theorem avoid_pair (hf : Nondegenerate F) (hp : cut F < p)
    {i j : Slot 6} (h : i ≠ j) : ¬(p:ℤ)∣obstacle F i j := by
  apply avoid_small (hf.obstacle_ne h)
  apply lt_of_le_of_lt _ hp
  unfold cut
  apply le_trans _ (Nat.le_add_left _ _)
  exact Finset.le_sup_of_le (mem_univ i) (Finset.le_sup (f:=fun j => (obstacle F i j).natAbs) (mem_univ j))

variable [Fact p.Prime]

theorem large_disc (hf : Nondegenerate F) (hp : cut F < p) :
    (2:ZMod p) ≠ 0 ∧ (F.a:ZMod p) ≠ 0 ∧ (disc F:ZMod p) ≠ 0 := by
  have h₂ : ¬(p:ℤ)∣2 := avoid_small (by decide) (by
    have := cut_low F
    change 2 < p
    omega)
  unfold cut at hp
  exact ⟨by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).not.mpr h₂,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr (avoid_small hf.a_ne (by omega)),
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr (avoid_small hf.positive.ne' (by omega))⟩

theorem distinct_at (hf : Nondegenerate F) (hp : cut F < p)
    {i j : Slot 6} (h : i ≠ j) {z : ZMod p × ZMod p}
    (hi : V F z.1 z.2 i = 0) (hj : V F z.1 z.2 j = 0) : z = 0 := by
  have hz : ∀ k : Slot 6, V F z.1 z.2 k = 0 →
      (p:ℤ) ∣ V F (z.1.val:ℤ) (z.2.val:ℤ) k := by
    intro k hk
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rcases k with _ | k <;> simpa [V] using hk
  obtain ⟨hx,hy⟩ := common_coordinate (Fact.out : p.Prime) (hz i hi) (hz j hj) (avoid_pair F hf hp h)
  apply Prod.ext
  · simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx
  · simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hy

def bearing (p : ℕ) [Fact p.Prime] (i : Fin 6) : Option (ZMod p) :=
  if (F.left i:ZMod p) = 0 then none else some (-(F.right i:ZMod p) / F.left i)

theorem ray_iff (hf : Nondegenerate F) (hp : cut F < p) (i : Fin 6) (z : ZMod p × ZMod p) :
    V F z.1 z.2 (some i) = 0 ↔ onLine (bearing F p i) z := by
  by_cases h : (F.left i:ZMod p) = 0
  · have hr : (F.right i:ZMod p) ≠ 0 := by
      intro e
      have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr
        (avoid_pair F hf hp (show (none:Slot 6) ≠ some i by simp))
      exact he (by simp [obstacle,crossRes,h,e])
    simp [bearing,h,V,onLine,hr]
  rw [bearing,ite_eq_right h,onLine,V]
  rw [div_mul_eq_mul_div,eq_div_iff h]
  constructor
  · intro ha
    linear_combination ha
  · intro ha
    linear_combination ha

theorem bearing_inj (hf : Nondegenerate F) (hp : cut F < p) :
    Function.Injective (bearing F p) := by
  intro i j he
  by_contra hn
  let z := ray (bearing F p i) 1
  have h : onLine (bearing F p i) z := ray_onLine _ _
  have h' : onLine (bearing F p j) z := he ▸ h
  exact ray_ne_zero _ one_ne_zero (distinct_at F hf hp (fun e => hn (Option.some.inj e))
    ((ray_iff F hf hp i z).mpr h) ((ray_iff F hf hp j z).mpr h'))

theorem line_card (hf : Nondegenerate F) (hp : cut F < p) :
    (univ.filter (fun z : ZMod p × ZMod p =>
       V F z.1 z.2 none ≠ 0 ∧ ∃ i : Fin 6, V F z.1 z.2 (some i) = 0)).card =
      6 * (p-1) := by
  have he := projective_count univ (bearing F p) (bearing_inj F hf hp)
    (univ.filter (fun z : ZMod p × ZMod p =>
       V F z.1 z.2 none ≠ 0 ∧ ∃ i : Fin 6, V F z.1 z.2 (some i) = 0)) (by
    intro z
    simp only [mem_filter,mem_univ,true_and,← ray_iff F hf hp]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨fun e => h (by simp [e,V]),h'⟩
    · rintro ⟨h,i,hi⟩
      exact ⟨fun e => h (distinct_at F hf hp (by simp : (none:Slot 6) ≠ some i) e hi),i,hi⟩)
  simpa only [ZMod.card,card_univ,Fintype.card_fin] using he

def quadSlopes (p : ℕ) [Fact p.Prime] :=
  univ.filter fun t : ZMod p => V F t 1 none = 0

theorem slope_iff (hf : Nondegenerate F) (hp : cut F < p) (t : ZMod p) :
    V F t 1 none = 0 ↔ (2*(F.a:ZMod p)*t + F.b)^2 = disc F := by
  obtain ⟨h₂,ha,-⟩ := large_disc F hf hp
  have hid : (2*(F.a:ZMod p)*t + F.b)^2 - (disc F:ZMod p) =
      (2:ZMod p)^2*F.a * V F t 1 none := by simp only [V,disc]; push_cast; ring
  conv_rhs => rw [← sub_eq_zero,hid,mul_eq_zero,
    or_iff_right (mul_ne_zero (pow_ne_zero _ h₂) ha)]

theorem char_cases (hf : Nondegenerate F) (hp : cut F < p) :
    (legendreSym p (disc F):ℝ) = 1 ∨ (legendreSym p (disc F):ℝ) = -1 := by
  by_cases hs : IsSquare (disc F : ZMod p)
  · left
    exact_mod_cast (legendreSym.eq_one_iff p (large_disc F hf hp).2.2).mpr hs
  · right
    exact_mod_cast (legendreSym.eq_neg_one_iff p).mpr hs

theorem slope_card (hf : Nondegenerate F) (hp : cut F < p) :
    ((quadSlopes F p).card : ℝ) = 1 + (legendreSym p (disc F):ℝ) := by
  obtain ⟨h₂,ha,hD⟩ := large_disc F hf hp
  by_cases hs : IsSquare (disc F : ZMod p)
  · have hl := (legendreSym.eq_one_iff p hD).mpr hs
    obtain ⟨d,hd⟩ := (isSquare_iff_exists_sq _).mp hs
    let a := (d-F.b)/(2*(F.a:ZMod p))
    let b := (-d-F.b)/(2*(F.a:ZMod p))
    have h₀ := mul_ne_zero h₂ ha
    have h₁ : 2*(F.a:ZMod p)*a + F.b = d := by
      dsimp [a]
      field_simp
      <;> ring
    have h₂' : 2*(F.a:ZMod p)*b + F.b = -d := by
      dsimp [b]
      field_simp
      <;> ring
    have hne : a ≠ b := by
      intro h
      rw [h] at h₁
      have he : 2*d = 0 := by linear_combination h₂' - h₁
      exact hD (by rw [hd,(mul_eq_zero.mp he).resolve_left h₂];simp)
    have hq : quadSlopes F p = {a,b} := by
      ext x
      simp only [quadSlopes,mem_filter,mem_univ,true_and,slope_iff F hf hp,hd,
        sq_eq_sq_iff_eq_or_eq_neg,mem_insert,mem_singleton]
      constructor
      · rintro (h|h)
        · exact Or.inl (mul_left_cancel₀ h₀ (by linear_combination h-h₁))
        · exact Or.inr (mul_left_cancel₀ h₀ (by linear_combination h-h₂'))
      · rintro (rfl|rfl)
        · exact Or.inl h₁
        · exact Or.inr h₂'
    rw [hq,card_pair hne,hl]
    norm_num
  · have hl := (legendreSym.eq_neg_one_iff p (a := disc F)).mpr hs
    have hq : quadSlopes F p = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      exact hs ((isSquare_iff_exists_sq _).mpr
        ⟨_,((slope_iff F hf hp x).mp (mem_filter.mp hx).2).symm⟩)
    rw [hq,card_empty,hl]
    norm_num

def quadZeros (p : ℕ) [Fact p.Prime] :=
  univ.filter fun z : ZMod p × ZMod p => V F z.1 z.2 none = 0

theorem zero_card (hf : Nondegenerate F) (hp : cut F < p) :
    (quadZeros F p).card = 1 + (quadSlopes F p).card * (p-1) := by
  have ha := (large_disc F hf hp).2.1
  have hz : (0:ZMod p × ZMod p) ∈ quadZeros F p := mem_filter.mpr ⟨mem_univ _,by simp [V]⟩
  have he : ((quadZeros F p).erase 0).card =
      (quadSlopes F p).card * (Fintype.card (ZMod p)-1) := by
    apply projective_count (quadSlopes F p) some (by intro x y h; exact Option.some.inj h)
    intro z
    simp only [mem_erase,quadZeros,mem_filter,mem_univ,true_and,quadSlopes,onLine]
    have hr (t : ZMod p) (h : z.1 = t*z.2) :
        V F z.1 z.2 none = V F t 1 none * z.2^2 := by simp only [V,h]; ring
    constructor
    · rintro ⟨hne,hq⟩
      have hy : z.2 ≠ 0 := by
        intro hy
        have hx : z.1 = 0 := by simpa [V,hy,ha] using hq
        exact hne (Prod.ext hx hy)
      have h : z.1 = (z.1/z.2)*z.2 := (div_mul_cancel₀ z.1 hy).symm
      exact ⟨hne,_,(mul_eq_zero.mp ((hr _ h).symm.trans hq)).resolve_right
        (pow_ne_zero 2 hy),h⟩
    · rintro ⟨hne,t,ht,ht'⟩
      exact ⟨hne,by rw [hr t ht',ht,zero_mul]⟩
  rw [ZMod.card,card_erase_of_mem hz] at he
  have hv := card_pos.mpr (show (quadZeros F p).Nonempty from ⟨0,hz⟩)
  omega

theorem unit_eq (hf : Nondegenerate F) (hp : cut F < p) :
    ((univ.filter (fun z : ZMod p × ZMod p => V F z.1 z.2 none ≠ 0)).card : ℝ) =
    ((p:ℝ)-1)*((p:ℝ)-legendreSym p (disc F)) := by
  have hu : (univ.filter (fun z : ZMod p × ZMod p => V F z.1 z.2 none ≠ 0)).card +
      (quadZeros F p).card = p^2 := by
    rw [add_comm]
    simpa only [quadZeros,ne_eq,card_univ,Fintype.card_prod,ZMod.card,pow_two] using
      (card_filter_add_card_filter_not (s:=(univ : Finset (ZMod p × ZMod p)))
        (fun z => V F z.1 z.2 none = 0))
  rw [zero_card F hf hp] at hu
  have h := congrArg (fun n : ℕ => (n:ℝ)) hu
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_mul,
    Nat.cast_sub (Fact.out : p.Prime).one_lt.le,Nat.cast_one,Nat.cast_pow,slope_card F hf hp] at h
  linear_combination h

theorem unit_card (hf : Nondegenerate F) (hp : cut F < p) :
    (p-1)^2 ≤ (univ.filter (fun z : ZMod p × ZMod p => V F z.1 z.2 none ≠ 0)).card := by
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_pow,Nat.cast_sub (Fact.out : p.Prime).one_lt.le,
    Nat.cast_one,unit_eq F hf hp]
  have h₁ : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rcases char_cases F hf hp with h|h <;> rw [h] <;> nlinarith

theorem density_exact (hf : Nondegenerate F) (hp : cut F < p) :
    density F p =
      (1+(7+(legendreSym p (disc F):ℝ))*((p:ℝ)-1))/(p:ℝ)^2 := by
  let L := univ.filter (fun z : ZMod p × ZMod p =>
      V F z.1 z.2 none ≠ 0 ∧ ∃ i : Fin 6, V F z.1 z.2 (some i) = 0)
  have hh : banned F p = quadZeros F p ∪ L := by
    ext z
    simp only [banned,quadZeros,L,mem_filter,mem_univ,true_and,mem_union]
    constructor
    · rintro ⟨_|i,hi⟩
      · exact Or.inl hi
      · by_cases h : V F z.1 z.2 none = 0
        · exact Or.inl h
        exact Or.inr ⟨h,i,hi⟩
    · rintro (h|⟨-,i,hi⟩)
      · exact ⟨none,h⟩
      · exact ⟨some i,hi⟩
  have hd : Disjoint (quadZeros F p) L :=
    disjoint_left.mpr fun _ hx hy => (mem_filter.mp hy).2.1 (mem_filter.mp hx).2
  have hL : L.card = 6*(p-1) := line_card F hf hp
  rw [density,dite_eq_left (Fact.out : p.Prime)]
  dsimp only
  rw [hh,card_union_of_disjoint hd,hL,zero_card F hf hp]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
    Nat.cast_sub (Fact.out : p.Prime).one_lt.le,slope_card F hf hp]
  ring

theorem density_bound (hf : Nondegenerate F) (hp : cut F < p) :
    0 ≤ density F p ∧ density F p ≤ 1/2 ∧ density F p ≤ 9/(p:ℝ) := by
  have h : (19:ℝ) ≤ p := by exact_mod_cast (cut_low F).trans hp.le
  have h₀ : (0:ℝ) < p := by linarith
  have hn : 0 ≤ density F p := by
    rw [density,dite_eq_left (Fact.out : p.Prime)]
    dsimp only
    positivity
  have hu : density F p ≤ 9/(p:ℝ) := by
    rw [density_exact F hf hp]
    rcases char_cases F hf hp with he|he <;> rw [he] <;> field_simp <;> linarith
  exact ⟨hn,hu.trans (by field_simp;linarith),hu⟩

end DotsLift.CrossPeak
#print axioms DotsLift.CrossPeak.line_card
#print axioms DotsLift.CrossPeak.unit_card
#print axioms DotsLift.CrossPeak.density_exact
#print axioms DotsLift.CrossPeak.density_bound
