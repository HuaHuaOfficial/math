import RootCharInertia

/-! The remaining negative-unit square class is ramified at 2.
The proof uses integral trace, norm, and the two square residues modulo 4. -/
noncomputable section
open scoped Classical NumberField Pointwise Topology
namespace G5.RootChar
open G5.AstraFrob NumberField Ideal MulAction

theorem int_trace_fixed {n : ℤ} {r x : ZI} {τ : GI}
    (hr : r^2=(n:ZI)) (ht : τ • r= -r)
    (hx : ∀ h : stabilizer GI r,h.val • x=x) (g : GI) :
    g • (τ • x+x)=τ • x+x := by
  rw [smul_add,←mul_smul]
  rcases int_root_sign hr g with hg|hg
  · rw [coset_value hx (g*τ) τ (by rw [mul_smul,ht,smul_neg,hg]),
      coset_value hx g 1 (by rw [hg,one_smul]),one_smul]
  rw [coset_value hx (g*τ) 1 (by rw [mul_smul,ht,smul_neg,hg,neg_neg,one_smul]),
    coset_value hx g τ (hg.trans ht.symm),one_smul,add_comm]

theorem int_norm_fixed {n : ℤ} {r x : ZI} {τ : GI}
    (hr : r^2=(n:ZI)) (ht : τ • r= -r)
    (hx : ∀ h : stabilizer GI r,h.val • x=x) (g : GI) :
    g • ((τ • x)*x)=(τ • x)*x := by
  rw [i_mul,←mul_smul]
  rcases int_root_sign hr g with hg|hg
  · rw [coset_value hx (g*τ) τ (by rw [mul_smul,ht,smul_neg,hg]),
      coset_value hx g 1 (by rw [hg,one_smul]),one_smul]
  rw [coset_value hx (g*τ) 1 (by rw [mul_smul,ht,smul_neg,hg,neg_neg,one_smul]),
    coset_value hx g τ (hg.trans ht.symm),one_smul,mul_comm]

theorem even_of_square_sum {a t u : ℤ} (he : t^2+a^2=4*u) : (2:ℤ)∣a := by
  have hh := congrArg (fun z : ℤ ↦ (z:ZMod 4)) he
  push_cast at hh
  rw [show (4:ZMod 4)=0 by decide,zero_mul] at hh
  have h : ∀ x y : ZMod 4,x^2+y^2=0 →
      ZMod.castHom (by decide : 2∣4) (ZMod 2) y=0 := by decide
  simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using h _ _ hh

theorem gaussian_residue {r x : ZI} {τ : GI}
    (hr : r^2= -1) (ht : τ • r= -r)
    (hx : ∀ h : stabilizer GI r,h.val • x=x)
    (Q : Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) 2] :
    Ideal.Quotient.mk Q (τ • x)=Ideal.Quotient.mk Q x := by
  have hr' : r^2=((-1:ℤ):ZI) := by simpa using hr
  let y := τ • x-x
  obtain ⟨a,ha⟩ := int_of_fixed (y*r) (by
    intro g
    rw [i_mul]
    rcases int_difference_sign hr' ht hx g with ⟨h,g'⟩|⟨h,g'⟩ <;>
      simp only [y,h,g',neg_mul_neg])
  obtain ⟨t,ht'⟩ := int_of_fixed (τ • x+x) (int_trace_fixed hr' ht hx)
  obtain ⟨u,hu⟩ := int_of_fixed ((τ • x)*x) (int_norm_fixed hr' ht hx)
  have ha2 : (a:ZI)^2= -y^2 := by rw [ha,mul_pow,hr];ring
  have he : t^2+a^2=4*u := by
    have he' : (t:ZI)^2+(a:ZI)^2=4*(u:ZI) := by
      rw [ht',hu,ha2]
      dsimp [y]
      ring
    exact_mod_cast he'
  have haQ : Ideal.Quotient.mk Q (a:ZI)=0 := by
    rw [map_intCast,CharP.intCast_eq_zero_iff _ 2]
    exact even_of_square_sum he
  rw [←sub_eq_zero,←map_sub]
  apply sq_eq_zero_iff.mp
  change Ideal.Quotient.mk Q y^2=0
  have hy2 : y^2= -(a:ZI)^2 := by rw [ha2,neg_neg]
  rw [←map_pow,hy2,map_neg,map_pow,haQ,zero_pow (by decide),neg_zero]

theorem gaussian_inertia {r : ZI} {τ : GI} (hr : r^2= -1) (ht : τ • r= -r) :
    ∃ σ : GI,AtInertia 2 σ ∧ σ • r= -r := by
  let : TopologicalSpace ZI := ⊥
  let : DiscreteTopology ZI := ⟨rfl⟩
  let : ContinuousSMul GI ZI := integer_continuous
  have hH : IsOpen (stabilizer GI r:Set GI) := stabilizer_isOpen GI r
  have : CompactSpace (stabilizer GI r) :=
    isCompact_iff_compactSpace.mp ((stabilizer GI r).isClosed_of_isOpen hH).isCompact
  obtain ⟨Q,hQ,hpQ⟩ := prime_above Nat.prime_two
  obtain ⟨u,hu⟩ := inertia_adjust (stabilizer GI r) Q τ
    (fun _ hx ↦ gaussian_residue hr ht hx Q)
  refine ⟨τ*u.val,⟨Q,hQ,hpQ,hu⟩,?_⟩
  rw [mul_smul,show u.val • r=r from u.property,ht]

end G5.RootChar
#print axioms G5.RootChar.gaussian_residue
#print axioms G5.RootChar.gaussian_inertia
