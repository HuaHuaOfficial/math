import RootCharRepresentative

/-! Inertia detects every prime factor of the signed squarefree radical,
including the prime 2. All automorphisms act in the fixed absolute closure. -/
noncomputable section
open scoped Classical NumberField Pointwise Topology
namespace G5.RootChar
open G5.AstraFrob NumberField Ideal MulAction

theorem int_root_sign {n : ℤ} {r : ZI} (hr : r^2=(n:ZI)) (g : GI) :
    g • r=r ∨ g • r= -r := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [←i_pow,hr]
  exact map_intCast (MulSemiringAction.toRingHom GI ZI g) n

theorem int_difference_sign {n : ℤ} {r x : ZI} {τ : GI}
    (hr : r^2=(n:ZI)) (ht : τ • r= -r)
    (hx : ∀ h : stabilizer GI r,h.val • x=x) (g : GI) :
    (g • r=r ∧ g • (τ • x-x)=τ • x-x) ∨
    (g • r= -r ∧ g • (τ • x-x)= -(τ • x-x)) := by
  rw [smul_sub,←mul_smul]
  rcases int_root_sign hr g with hg|hg
  · refine .inl ⟨hg,?_⟩
    rw [coset_value hx (g*τ) τ (by rw [mul_smul,ht,smul_neg,hg]),
      coset_value hx g 1 (by rw [hg,one_smul]),one_smul]
  refine .inr ⟨hg,?_⟩
  rw [coset_value hx (g*τ) 1 (by rw [mul_smul,ht,smul_neg,hg,neg_neg,one_smul]),
    coset_value hx g τ (hg.trans ht.symm),one_smul,neg_sub]

theorem squarefree_cofactor {n : ℤ} (hn : Squarefree n.natAbs) {p : ℕ}
    (hp : p.Prime) (hd : (p:ℤ)∣n) :
    ∃ m : ℤ,n=(p:ℤ)*m ∧ ¬(p:ℤ)∣m := by
  obtain ⟨m,hm⟩ := hd
  refine ⟨m,hm,?_⟩
  intro hd'
  obtain ⟨b,hb⟩ := hd'
  have hsq : (p*p:ℤ)∣n := ⟨b,by rw [hm,hb];ring⟩
  have hnat := Int.natAbs_dvd_natAbs.mpr hsq
  have hh : p*p∣n.natAbs := by simpa only [Int.natAbs_mul,Int.natAbs_natCast] using hnat
  exact (Nat.squarefree_iff_prime_squarefree.mp hn p hp) hh

theorem squarefree_square_divisor {n a b : ℤ} (hn : Squarefree n.natAbs)
    {p : ℕ} (hp : p.Prime) (hd : (p:ℤ)∣n) (he : a^2=b*n) : (p:ℤ)∣b := by
  obtain ⟨m,hm,hmp⟩ := squarefree_cofactor hn hp hd
  have hpz := Nat.prime_iff_prime_int.mp hp
  obtain ⟨t,ht⟩ := hpz.dvd_of_dvd_pow (show (p:ℤ)∣a^2 by rw [he];exact dvd_mul_of_dvd_right hd b)
  have he' : (p:ℤ)*t^2=b*m := by
    apply mul_left_cancel₀ hpz.ne_zero
    rw [hm,ht] at he
    linear_combination he
  exact (hpz.dvd_mul.mp (he' ▸ dvd_mul_right (p:ℤ) (t^2))).resolve_right hmp

theorem int_residue_sign {n : ℤ} {r x : ZI} {τ : GI}
    (hn : Squarefree n.natAbs) {p : ℕ} (hp : p.Prime) (hd : (p:ℤ)∣n)
    (hr : r^2=(n:ZI)) (ht : τ • r= -r)
    (hx : ∀ h : stabilizer GI r,h.val • x=x)
    (Q : Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) p] :
    Ideal.Quotient.mk Q (τ • x)=Ideal.Quotient.mk Q x := by
  let y := τ • x-x
  obtain ⟨a,ha⟩ := int_of_fixed (y*r) (by
    intro g
    rw [i_mul]
    rcases int_difference_sign hr ht hx g with ⟨h,g'⟩|⟨h,g'⟩ <;>
      simp only [y,h,g',neg_mul_neg])
  obtain ⟨b,hb⟩ := int_of_fixed (y^2) (by
    intro g
    rw [i_pow]
    rcases int_difference_sign hr ht hx g with ⟨_,g'⟩|⟨_,g'⟩ <;>
      simp only [y,g',neg_sq])
  have he : a^2=b*n := by
    have e : (a:ZI)^2=(b:ZI)*(n:ZI) := by rw [ha,hb,mul_pow,hr]
    exact_mod_cast e
  have hpb := squarefree_square_divisor hn hp hd he
  rw [←sub_eq_zero,←map_sub]
  apply sq_eq_zero_iff.mp
  change Ideal.Quotient.mk Q y^2=0
  rw [←map_pow,←hb,map_intCast,CharP.intCast_eq_zero_iff _ p]
  exact hpb

theorem refine_to_inertia {n : ℤ} {r : ZI} {τ : GI}
    (hn : Squarefree n.natAbs) {p : ℕ} (hp : p.Prime) (hd : (p:ℤ)∣n)
    (hr : r^2=(n:ZI)) (ht : τ • r= -r) :
    ∃ σ : GI,AtInertia p σ ∧ σ • r= -r := by
  let : TopologicalSpace ZI := ⊥
  let : DiscreteTopology ZI := ⟨rfl⟩
  let : ContinuousSMul GI ZI := integer_continuous
  have hH : IsOpen (stabilizer GI r:Set GI) := stabilizer_isOpen GI r
  have : CompactSpace (stabilizer GI r) :=
    isCompact_iff_compactSpace.mp ((stabilizer GI r).isClosed_of_isOpen hH).isCompact
  obtain ⟨Q,hQ,hpQ⟩ := prime_above hp
  obtain ⟨u,hu⟩ := inertia_adjust (stabilizer GI r) Q τ
    (fun _ hx ↦ int_residue_sign hn hp hd hr ht hx Q)
  refine ⟨τ*u.val,⟨Q,hQ,hpQ,hu⟩,?_⟩
  rw [mul_smul,show u.val • r=r from u.property,ht]

end G5.RootChar
#print axioms G5.RootChar.squarefree_square_divisor
#print axioms G5.RootChar.refine_to_inertia
