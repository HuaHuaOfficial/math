import ReciprocalSums.Arithmetic.Density

/-! Exact CRT product of residue sets. Composite moduli are treated in
the same pair of integral coordinates used in the weighted mass. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Function
namespace ReciprocalSums.ChineseRemainder
open ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle ReciprocalSums.Count ReciprocalSums.Transference ReciprocalSums.Lattice ReciprocalSums.Density
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K N L A B C a b x y : ℕ} {t η : ℚ} {H : ℝ}

def plane (q : ι → ℕ) (hq : Pairwise (Nat.Coprime on q)) :
    (ZMod (∏ i, q i) × ZMod (∏ i, q i)) ≃ ∀ i, ZMod (q i) × ZMod (q i) where
  toFun z i := (ZMod.prodEquivPi q hq z.1 i,ZMod.prodEquivPi q hq z.2 i)
  invFun f := ((ZMod.prodEquivPi q hq).symm (fun i => (f i).1),
    (ZMod.prodEquivPi q hq).symm (fun i => (f i).2))
  left_inv z := Prod.ext ((ZMod.prodEquivPi q hq).symm_apply_apply z.1)
    ((ZMod.prodEquivPi q hq).symm_apply_apply z.2)
  right_inv f := by
    dsimp only
    rw [(ZMod.prodEquivPi q hq).apply_symm_apply,(ZMod.prodEquivPi q hq).apply_symm_apply]

omit [DecidableEq ι] in
theorem plane_red (q : ι → ℕ) (hq : Pairwise (Nat.Coprime on q)) (z : ℕ × ℕ) (i : ι) :
    plane q hq (red (∏ i, q i) z) i = red (q i) z := by
  change (ZMod.prodEquivPi q hq (z.1 : ZMod (∏ i, q i)) i,
    ZMod.prodEquivPi q hq (z.2 : ZMod (∏ i, q i)) i) = _
  rw [map_natCast,map_natCast]
  rfl

def residues (q : ι → ℕ) (hq : Pairwise (Nat.Coprime on q))
    (S : ∀ i, Finset (ZMod (q i) × ZMod (q i))) :
    Finset (ZMod (∏ i, q i) × ZMod (∏ i, q i)) :=
  (Fintype.piFinset S).map (plane q hq).symm.toEmbedding

theorem card_residues (q : ι → ℕ) (hq : Pairwise (Nat.Coprime on q))
    (S : ∀ i, Finset (ZMod (q i) × ZMod (q i))) :
    (residues q hq S).card = ∏ i, (S i).card := by
  rw [residues,Finset.card_map,Fintype.card_piFinset]

theorem membership (q : ι → ℕ) (hq : Pairwise (Nat.Coprime on q))
    (S : ∀ i, Finset (ZMod (q i) × ZMod (q i))) (z : ℕ × ℕ) :
    red (∏ i, q i) z ∈ residues q hq S ↔ ∀ i, red (q i) z ∈ S i := by
  rw [residues,Finset.mem_map]
  constructor
  · rintro ⟨w,hw,he⟩ i
    have e := (plane q hq).eq_symm_apply.mp he.symm
    rw [← plane_red q hq,e]
    exact Fintype.mem_piFinset.mp hw i
  · intro h
    refine ⟨plane q hq (red (∏ i, q i) z), Fintype.mem_piFinset.mpr ?_,
      (plane q hq).symm_apply_apply _⟩
    intro i
    rw [plane_red]
    exact h i

local instance primeFact (r : Nat.Primes) : Fact r.val.Prime := ⟨r.property⟩

variable (r : ι → Nat.Primes) (hinj : Function.Injective r)
omit [Fintype ι] [DecidableEq ι] in
include hinj in
theorem coprime : Pairwise (Nat.Coprime on (fun i => (r i).val)) := by
  intro i j hij
  exact (Nat.coprime_primes (r i).property (r j).property).mpr
    (fun e => hij (hinj (Subtype.ext e)))

def mainSet (K : ℕ) (s : ι → Finset (Fin 4)) :=
  residues (fun i => (r i).val) (coprime r hinj)
    (fun i => ReciprocalSums.Arithmetic.Local.lineBad (K:ZMod (r i).val) (s i))

def unitSet (K : ℕ) :=
  residues (fun i => (r i).val) (coprime r hinj)
    (fun i => ReciprocalSums.Arithmetic.Local.normUnit (K:ZMod (r i).val))

def semiSet (K : ℕ) (s : ι → Finset (Fin 4)) :=
  residues (fun i => (r i).val) (coprime r hinj)
    (fun i => ReciprocalSums.Arithmetic.Local.semiBad (K:ZMod (r i).val) (s i))

theorem main_count (K : ℕ) (s : ι → Finset (Fin 4)) :
    ((mainSet r hinj K s).card : ℝ) / (unitSet r hinj K).card =
      ∏ i, lineDensity K (r i).val (s i) := by
  unfold mainSet unitSet lineDensity
  rw [card_residues,card_residues, Nat.cast_prod, Nat.cast_prod,Finset.prod_div_distrib]

theorem semi_count (K : ℕ) (s : ι → Finset (Fin 4)) :
    ((semiSet r hinj K s).card : ℝ) / (↑(∏ i, (r i).val):ℝ)^2 =
      ∏ i, semiDensity K (r i).val (s i) := by
  unfold semiSet semiDensity
  rw [card_residues,Nat.cast_prod,Nat.cast_prod,Finset.prod_div_distrib,Finset.prod_pow]

theorem main_actual (h : RawLocal K N L A B C a b)
    (hr : Strict K t η) (hh : 0<H) (hz : (x,y)∈box L a b t η H)
    (hd : ∀ i, ¬(r i).val∣N) (s : ι → Finset (Fin 4)) :
    red (∏ i, (r i).val) (x,y) ∈ mainSet r hinj K s ↔
      ∀ i, ¬(r i).val∣normQ K C (x,y) ∧ ∃ j ∈ s i, (r i).val∣linearQ K A B (x,y) j := by
  unfold mainSet
  rw [membership]
  exact forall_congr' (fun i => (local_events h hr hh hz (hd i) (s i)).1)

theorem semi_actual (h : RawLocal K N L A B C a b)
    (hr : Strict K t η) (hh : 0<H) (hz : (x,y)∈box L a b t η H)
    (hd : ∀ i, ¬(r i).val∣N) (s : ι → Finset (Fin 4)) :
    red (∏ i, (r i).val) (x,y) ∈ semiSet r hinj K s ↔
      ∀ i, (r i).val∣normQ K C (x,y) ∨ ∃ j ∈ s i, (r i).val∣linearQ K A B (x,y) j := by
  unfold semiSet
  rw [membership]
  exact forall_congr' (fun i => (local_events h hr hh hz (hd i) (s i)).2)

end ReciprocalSums.ChineseRemainder
end
