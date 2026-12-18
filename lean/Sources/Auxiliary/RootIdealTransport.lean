import RootTransportSieve
import AstraIdealResidue

/-! The true ideal-divisibility locus injects into a box of the expected smaller volume. -/
noncomputable section
open scoped BigOperators Classical
namespace G5.RootIdealTransport
open AstraMean AstraMean.Lattice AstraBuchstab
open G5.RootTransportMoment

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
def identityPerm : LocalPerm := fun _ ↦ Equiv.refl _

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [CharZero R]
    [Ring.HasFiniteQuotients R] [Module.Finite ℤ R] [Module.Free ℤ R]
    (e : ZBasis R)

def actualCount (K : ℤ) (P : Finset ℕ) (s : ℕ → Finset (Fin 4)) (F : LocalPerm)
    (a : Ideal R) (S : Finset R) : ℕ :=
  (S.filter (fun x ↦ x∈a ∧ ∀ p∈P,¬bad K s F p (coord e x))).card

theorem lift_count {j X : ℕ} {a : Ideal R} (h : Shell j a)
    (K : ℤ) (P : Finset ℕ) (s : ℕ → Finset (Fin 4)) (F : LocalPerm)
    (S : Finset R) (hS : ∀ x∈S,height (coord e x)≤X)
    (havoid : ∀ p∈P,¬p∣Ideal.absNorm a*Ideal.absNorm (companion e a)) :
    ∃ E : LocalPerm, actualCount e K P s F a S ≤
      G5.RootTransportSieve.count K P s E (boxWidth e j X) := by
  let E : LocalPerm := fun p ↦ if hp : p.val∈P then
      (Classical.choose (exists_liftIdeal_equiv e p.val h.ne (havoid p.val hp))).trans (F p)
    else F p
  have hE (p : Nat.Primes) (hp : p.val∈P) (x : R) (hx : x∈a) :
      E p (G5.RootSignedBox.red p.val (liftIdeal e a x)) = F p (G5.RootSignedBox.red p.val (coord e x)) := by
    simp only [E,dite_eq_left hp,Equiv.trans_apply]
    exact congrArg (F p) (Classical.choose_spec (exists_liftIdeal_equiv e p.val h.ne (havoid p.val hp)) x hx)
  refine ⟨E,?_⟩
  unfold actualCount G5.RootTransportSieve.count
  apply Finset.card_le_card_of_injOn (fun x ↦ liftIdeal e a x)
  · intro x hx
    dsimp only
    obtain ⟨hxS,hxa,hbad⟩ := Finset.mem_filter.mp hx
    have hv : height (liftIdeal e a x)≤boxWidth e j X := by
      simpa only [coord_elem] using h.vheight e (hS x hxS) (liftIdeal_spec e h.ne hxa).1
    obtain ⟨hv1,hv2⟩ := max_le_iff.mp hv
    apply Finset.mem_filter.mpr
    refine ⟨?_,?_⟩
    · apply Finset.mem_product.mpr
      exact ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
    · intro p hp hb
      obtain ⟨hpp,hbp⟩ := hb
      apply hbad p hp
      refine ⟨hpp,?_⟩
      let pp : Nat.Primes := ⟨p,hpp⟩
      have hh := (mem_localSet K (s p) pp (E pp)
        (G5.RootSignedBox.red p (liftIdeal e a x))).mp hbp
      apply (mem_localSet K (s p) pp (F pp) (G5.RootSignedBox.red p (coord e x))).mpr
      exact (hE pp hp x hxa) ▸ hh
  · intro x hx y hy he
    exact liftIdeal_inj e h.ne (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hy).2.1 he

omit [CharZero R] [Module.Finite ℤ R] [Module.Free ℤ R] in
theorem width_volume {j X : ℕ} {a : Ideal R} (h : Shell j a) :
    (boxWidth e j X:ℝ)^2 ≤
      4*(widthConstant e:ℝ)^2*(X:ℝ)^2/(Ideal.absNorm a:ℝ) := by
  have hn : (0:ℝ)<Ideal.absNorm a := by exact_mod_cast norm_pos h.ne
  have hy : (boxWidth e j X:ℝ)*(j:ℝ)≤(widthConstant e:ℝ)*(X:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (widthConstant e*X) j
  have ha : (Ideal.absNorm a:ℝ)≤(2*(j:ℝ))^2 := by exact_mod_cast h.hi
  apply (le_div_iff₀ hn).mpr
  calc
    _ ≤ (boxWidth e j X:ℝ)^2*(2*(j:ℝ))^2 := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = 4*((boxWidth e j X:ℝ)*(j:ℝ))^2 := by ring
    _ ≤ 4*((widthConstant e:ℝ)*(X:ℝ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy 2) (by norm_num)
    _ = _ := by ring

end G5.RootIdealTransport
#print axioms G5.RootIdealTransport.lift_count
#print axioms G5.RootIdealTransport.width_volume
