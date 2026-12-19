import ReciprocalSums.RayClassGroups.Quotient

/-!
# Largest finite tame quotient at each auxiliary prime

The field has the largest possible degree 2^v₂(r−1), and it contains
every two-primary anticyclotomic extension unramified off r.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary NumberField IntermediateField
open ReciprocalSums.Selmer ReciprocalSums.TameSymbols
open scoped Classical Pointwise

variable {H : Subgroup GI} {s : H} {r n : ℕ}

def height (r : ℕ) : ℕ := (r-1).factorization 2

theorem height_ge_three (hp : r.Prime) (h : r%8=1) : 3 ≤ height r := by
  have := hp.one_lt
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (show r-1≠0 by omega)).mp
  norm_num
  omega

theorem ExactTame.allowed (h : ExactTame H r s) {χ : H →* Digit n}
    (hχ : Signed r s χ) : 2^n∣r-1 := by
  by_cases hn : n=0
  · rw [hn,pow_zero];exact one_dvd _
  exact (h.2.2 n (Nat.pos_of_ne_zero hn)).1.mp ⟨χ,hχ,fun _ hφ => hφ.unique h.2.1 hχ⟩

def Largest (r : ℕ) (χ : H →* Digit (height r)) : Prop :=
  ∀ (N : Subgroup H) [N.Normal], IsOpen (N:Set H) → relations H r ⊆ N →
    ∀ n : ℕ, N.index=2^n → n≤height r ∧ χ.ker≤N

theorem ExactTame.largest (h : ExactTame H r s) (hp : r.Prime) (hr : r%8=1) :
    ∃ χ : H →* Digit (height r), Signed r s χ ∧ Largest r χ := by
  have hh := height_ge_three hp hr
  have := hp.one_lt
  have he (k : ℕ) : 2^k∣r-1 ↔ k≤height r :=
    Nat.prime_two.pow_dvd_iff_le_factorization (by omega)
  obtain ⟨χ,hχ,_⟩ := (h.2.2 (height r) (by omega)).1.mpr ((he _).mpr le_rfl)
  refine ⟨χ,hχ,?_⟩
  intro N hN ho hi n hn
  obtain ⟨φ,hφ,hk⟩ := (quotient_signed h.2.1 ho hi hn).2
  have hn' := (he n).mp (h.allowed hφ)
  refine ⟨hn',?_⟩
  rw [←hk,hφ.unique h.2.1 (hχ.restrict hn')]
  intro x hx
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hx,map_one]

variable {K : IntermediateField ℚ AA} [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {d : ℕ} [hr : Fact r.Prime] {δ ω α x : 𝓞 K}
    {f : 𝓞 K →+* ZMod r} {S : Finset ℕ} {γ : GI}

theorem maximal_at (hK : Module.finrank ℚ K=2)
    (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2= -(d:𝓞 K)) (hw : 2*ω=1+δ)
    (hb : K.fixingSubgroup=base (algebraMap (𝓞 K) ZI δ))
    (h : PrimeAt (algebraMap (𝓞 K) ZI) δ α
      (Fintype.card (ClassGroup (𝓞 K))) S γ f x) :
    ∃ a : K.fixingSubgroup, ExactTame K.fixingSubgroup r a ∧
      ∃ χ : K.fixingSubgroup →* Digit (height r), Signed r a χ ∧ Largest r χ := by
  have hδ' : (algebraMap (𝓞 K) ZI δ)^2= -(d:ZI) := by
    rw [←map_pow,hδ,map_neg,map_natCast]
  let : K.fixingSubgroup.Normal := by rw [hb];exact base_normal hδ'
  have ho : IsOpen (K.fixingSubgroup:Set GI) := by rw [hb];exact base_open _
  obtain ⟨u,ρ,he,hρ,_⟩ := pull_absolute K
  obtain ⟨a,ha,hf⟩ := full_anticyclotomic hK hd (by omega) (by omega) hδ hw hb h
  have := h.mod8
  obtain ⟨ξ,hξ,_⟩ := hf 1 (by decide) (by norm_num;omega)
  have ht := hξ.test ho he hρ hd hm hd7 hδ hw h (by decide)
  have h2 : ¬r∣2 := by
    have := h.prime.one_lt
    intro hh
    have := Nat.le_of_dvd (by decide : 0<2) hh
    omega
  have hx := exact_tame ho h.prime h2 (prime_at_split hδ hb h) ha ht
    (fun k hk hdv => (hf k hk hdv).imp (fun _ h' => h'.1))
  exact ⟨a,hx,hx.largest h.prime h.mod8⟩

end ReciprocalSums.RayClassGroups
