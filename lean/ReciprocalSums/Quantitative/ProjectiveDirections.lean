import ReciprocalSums.SimultaneousPrimes.CrossForms
import ReciprocalSums.Sieve.RootTransportMoment
import ReciprocalSums.Arithmetic.Basis
import ReciprocalSums.SimultaneousPrimes.CrossDistinct

/- Adapted from CrossMoment.lean, with arbitrary arity. -/

/-! Pull the linear events and the quadratic event through one
coordinate map. The maps need not agree at different primes. -/
noncomputable section
open scoped Classical
namespace ReciprocalSums.Quantitative.Upper
variable {κ : ℕ}
open ReciprocalSums.CrossPrime ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice
open G5.RootSignedBox G5.RootSignedCRT G5.RootSubsetMoment
open G5.RootTransportMoment (LocalPerm PrimePlane)
set_option autoImplicit false
set_option maxHeartbeats 700000

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

def raw (r s : Plane) (p : Nat.Primes) (z : PrimePlane p) : PrimePlane p :=
  (dot (red p.val r) z, dot (red p.val s) z)

theorem raw_bij (r s : Plane) (p : Nat.Primes) (h : ¬(p.val:ℤ)∣det r s) :
    Function.Bijective (raw r s p) := by
  have hm : det (red p.val r) (red p.val s) ≠ 0 := by
    simpa only [det,red,Int.cast_sub,Int.cast_mul] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr h
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro x y hxy
  have h₀ : dot (red p.val r) x = dot (red p.val r) y := congrArg Prod.fst hxy
  have h₁ : dot (red p.val s) x = dot (red p.val s) y := congrArg Prod.snd hxy
  unfold dot at h₀ h₁
  apply Prod.ext
  · apply mul_left_cancel₀ hm
    unfold det
    linear_combination (red p.val s).2 * h₀ - (red p.val r).2 * h₁
  · apply mul_left_cancel₀ hm
    unfold det
    linear_combination (red p.val r).1 * h₁ - (red p.val s).1 * h₀

def matrixPerm (r s : Plane) : LocalPerm :=
  fun p => if h : ¬(p.val:ℤ)∣det r s then Equiv.ofBijective _ (raw_bij r s p h)
    else Equiv.refl _

theorem matrixPerm_red (r s : Plane) (p : Nat.Primes) (h : ¬(p.val:ℤ)∣det r s) (z : Plane) :
    matrixPerm r s p (red p.val z) = red p.val (dot r z,dot s z) := by
  rw [matrixPerm,dite_eq_left h]
  change raw r s p (red p.val z) = _
  simp only [raw,red,dot,Int.cast_add,Int.cast_mul]

def banned (F : Forms κ) (p : ℕ) [Fact p.Prime] : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter (fun z => ∃ j : Slot κ, V F z.1 z.2 j = 0)

def density (F : Forms κ) (p : ℕ) : ℝ :=
  if h : p.Prime then
    let _ : Fact p.Prime := ⟨h⟩
    ((banned F p).card:ℝ)/(p:ℝ)^2
  else 0

def localSet (F : Forms κ) (p : Nat.Primes)
    (E : PrimePlane p ≃ PrimePlane p) : Finset (PrimePlane p) :=
  (banned F p.val).map E.symm.toEmbedding

theorem mem_localSet (F : Forms κ) (p : Nat.Primes)
    (E : PrimePlane p ≃ PrimePlane p) (z : PrimePlane p) :
    z∈localSet F p E ↔ ∃ j : Slot κ, V F (E z).1 (E z).2 j = 0 := by
  rw [localSet,Finset.mem_map]
  constructor
  · rintro ⟨w,hw,he⟩
    change E.symm w = z at he
    rw [← he,E.apply_symm_apply]
    exact (Finset.mem_filter.mp hw).2
  · intro h
    exact ⟨E z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,E.symm_apply_apply z⟩

theorem local_density (F : Forms κ) (p : Nat.Primes)
    (E : PrimePlane p ≃ PrimePlane p) :
    ((localSet F p E).card:ℝ)/(p.val:ℝ)^2 = density F p.val := by
  rw [localSet,Finset.card_map,density,dite_eq_left p.property]

def bad (F : Forms κ) (ρ : LocalPerm) (p : ℕ) (z : Plane) : Prop :=
  ∃ hp : p.Prime, ∃ j : Slot κ,
    V F (ρ ⟨p,hp⟩ (red p z)).1 (ρ ⟨p,hp⟩ (red p z)).2 j = 0

theorem subset_moment (F : Forms κ) (E : LocalPerm)
    (Y : ℕ) (T : Finset ℕ) (hp : ∀ p∈T,p.Prime) :
    |subsetMoment (G5.RootSignedBox.square Y) (fun _ ↦ 1) (bad F E) T -
      (2*(Y:ℝ))^2*(∏ p∈T,density F p)| ≤
      4*((Y:ℝ)*(∏ p∈T,p)+((∏ p∈T,p):ℝ)^2) := by
  let r : T → Nat.Primes := fun p ↦ ⟨p.val,hp p.val p.property⟩
  have hi : Function.Injective r := by
    intro x y he
    exact Subtype.ext (congrArg (fun p : Nat.Primes ↦ p.val) he)
  have he := count_error (fun p : T ↦ (r p).val) (ReciprocalSums.ChineseRemainder.coprime r hi)
    (fun p ↦ (r p).property.pos) Y (fun p ↦ localSet F (r p) (E (r p)))
  have hprod : (∏ p : T,((localSet F (r p) (E (r p))).card:ℝ)/(p.val:ℝ)^2) =
      ∏ p∈T,density F p := by
    have hd (p : T) : ((localSet F (r p) (E (r p))).card:ℝ)/(p.val:ℝ)^2 =
        density F p.val := local_density F _ _
    simp_rw [hd]
    exact Finset.prod_coe_sort T (fun p ↦ density F p)
  have hf : (G5.RootSignedBox.square Y).filter (fun z ↦ ∀ p : T,
      red (r p).val z∈localSet F (r p) (E (r p))) =
      (G5.RootSignedBox.square Y).filter (fun z ↦ ∀ p∈T,bad F E p z) := by
    apply Finset.filter_congr
    intro z _
    constructor
    · intro h p hpT
      exact ⟨hp p hpT,(mem_localSet F (r ⟨p,hpT⟩) (E (r ⟨p,hpT⟩)) (red p z)).mp (h ⟨p,hpT⟩)⟩
    · intro h p
      obtain ⟨hp',he'⟩ := h p.val p.property
      exact (mem_localSet F (r p) (E (r p)) (red p.val z)).mpr he'
  have hmod : (∏ p : T,(r p).val)=∏ p∈T,p := Finset.prod_coe_sort T id
  have hmodR : (∏ p : T,((r p).val:ℝ))=∏ p∈T,(p:ℝ) :=
    Finset.prod_coe_sort T (fun p ↦ (p:ℝ))
  change |((((G5.RootSignedBox.square Y).filter _).card:ℝ))-(2*(Y:ℝ))^2*
      (∏ p : T,((localSet F (r p) (E (r p))).card:ℝ)/(p.val:ℝ)^2)| ≤ _ at he
  rw [hprod,hf] at he
  unfold subsetMoment
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  simpa only [hmod,Nat.cast_prod,hmodR] using he

end ReciprocalSums.Quantitative.Upper
end

/- Adapted from CrossRays.lean, with arbitrary arity. -/

/-! Exact residue counts for an arbitrary primitive pencil, after deletion
of the finitely many non-transverse primes. The quadratic itself need not
be primitive. -/
noncomputable section
open scoped Classical
namespace ReciprocalSums.Quantitative.Upper
variable {κ : ℕ}
open ReciprocalSums.CrossPrime Finset
open ReciprocalSums.Arithmetic.Local (ray onLine ray_onLine ray_ne_zero projective_count)
set_option autoImplicit false
set_option maxHeartbeats 650000

variable (F : Forms κ)

def cut : ℕ := 19 + 64*(κ+1)^2 + F.a.natAbs + (disc F).natAbs +
    univ.sup (fun i => univ.sup (fun j => (obstacle F i j).natAbs))

variable {p : ℕ}

theorem cut_low : 19 ≤ cut F := by unfold cut; omega

theorem cut_limit : 64*(κ+1)^2 ≤ cut F := by unfold cut; omega

private theorem avoid_small {d : ℤ} (hn : d ≠ 0) (h : d.natAbs < p) : ¬(p:ℤ)∣d :=
  fun hd => (not_le_of_gt h) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hd))

theorem avoid_pair (hf : Nondegenerate F) (hp : cut F < p)
    {i j : Slot κ} (h : i ≠ j) : ¬(p:ℤ)∣obstacle F i j := by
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
    {i j : Slot κ} (h : i ≠ j) {z : ZMod p × ZMod p}
    (hi : V F z.1 z.2 i = 0) (hj : V F z.1 z.2 j = 0) : z = 0 := by
  have hz : ∀ k : Slot κ, V F z.1 z.2 k = 0 →
      (p:ℤ) ∣ V F (z.1.val:ℤ) (z.2.val:ℤ) k := by
    intro k hk
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rcases k with _ | k <;> simpa [V] using hk
  obtain ⟨hx,hy⟩ := common_coordinate (Fact.out : p.Prime) (hz i hi) (hz j hj) (avoid_pair F hf hp h)
  apply Prod.ext
  · simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx
  · simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hy

def bearing (p : ℕ) [Fact p.Prime] (i : Fin κ) : Option (ZMod p) :=
  if (F.left i:ZMod p) = 0 then none else some (-(F.right i:ZMod p) / F.left i)

theorem ray_iff (hf : Nondegenerate F) (hp : cut F < p) (i : Fin κ) (z : ZMod p × ZMod p) :
    V F z.1 z.2 (some i) = 0 ↔ onLine (bearing F p i) z := by
  by_cases h : (F.left i:ZMod p) = 0
  · have hr : (F.right i:ZMod p) ≠ 0 := by
      intro e
      have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr
        (avoid_pair F hf hp (show (none:Slot κ) ≠ some i by simp))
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
       V F z.1 z.2 none ≠ 0 ∧ ∃ i : Fin κ, V F z.1 z.2 (some i) = 0)).card =
      κ * (p-1) := by
  have he := projective_count univ (bearing F p) (bearing_inj F hf hp)
    (univ.filter (fun z : ZMod p × ZMod p =>
       V F z.1 z.2 none ≠ 0 ∧ ∃ i : Fin κ, V F z.1 z.2 (some i) = 0)) (by
    intro z
    simp only [mem_filter,mem_univ,true_and,← ray_iff F hf hp]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨fun e => h (by simp [e,V]),h'⟩
    · rintro ⟨h,i,hi⟩
      exact ⟨fun e => h (distinct_at F hf hp (by simp : (none:Slot κ) ≠ some i) e hi),i,hi⟩)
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
      (1+(((κ:ℝ)+1)+(legendreSym p (disc F):ℝ))*((p:ℝ)-1))/(p:ℝ)^2 := by
  let L := univ.filter (fun z : ZMod p × ZMod p =>
      V F z.1 z.2 none ≠ 0 ∧ ∃ i : Fin κ, V F z.1 z.2 (some i) = 0)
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
  have hL : L.card = κ*(p-1) := line_card F hf hp
  rw [density,dite_eq_left (Fact.out : p.Prime)]
  dsimp only
  rw [hh,card_union_of_disjoint hd,hL,zero_card F hf hp]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
    Nat.cast_sub (Fact.out : p.Prime).one_lt.le,slope_card F hf hp]
  ring

theorem density_bound (hf : Nondegenerate F) (hp : cut F < p) :
    0 ≤ density F p ∧ density F p ≤ 1/2 ∧ density F p ≤ ((κ:ℝ)+3)/(p:ℝ) := by
  have h : (19:ℝ) ≤ p := by exact_mod_cast (cut_low F).trans hp.le
  have hcut : (64:ℝ)*((κ:ℝ)+1)^2 ≤ p := by exact_mod_cast (cut_limit F).trans hp.le
  have hk : (0:ℝ) ≤ κ := by positivity
  have h₀ : (0:ℝ) < p := by linarith
  have hn : 0 ≤ density F p := by
    rw [density,dite_eq_left (Fact.out : p.Prime)]
    dsimp only
    positivity
  have hu : density F p ≤ ((κ:ℝ)+3)/(p:ℝ) := by
    rw [density_exact F hf hp]
    rcases char_cases F hf hp with he|he <;> rw [he] <;> field_simp <;> nlinarith
  exact ⟨hn,hu.trans (by field_simp;nlinarith),hu⟩

end ReciprocalSums.Quantitative.Upper
end
