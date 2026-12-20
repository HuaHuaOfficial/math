import ReciprocalSums.Sieve.RootJointInertia

set_option autoImplicit false
noncomputable section
namespace G5.RootJoint
open ReciprocalSums.Selmer ReciprocalSums.Frobenius

theorem finite_signs {I : Type*} [Finite I] {K j : ℕ} {ε m : ℚ}
    (smp : ReciprocalSums.EllipticCurves.Sample K ε m) (q : I→ℕ) (hinj : Function.Injective q)
    (hq : ∀ i, (q i).Prime) (ho : ∀ i, Odd (q i)) (c e χ : I→ℤ)
    (hn : ∀ i, (c i)^2-2*(e i)^2=(q i:ℤ)) (hχ : ∀ i, χ i=1 ∨ χ i= -1)
    {r s w ζ z : AA} {u : I→AA}
    (hr : r^2=ι ℚ m) (hs : s^2=ι ℚ (1-m)) (hw : w^2=2*(1+r))
    (hζ : IsOfFinOrder ζ) (hz : z^2=2) (hu : ∀ i, (u i)^2=(c i:AA)+(e i:AA)*z)
    (γ : GI) (hγ : FixPositive γ) (hγw : γ w= -w) (hγζ : γ ζ=ζ^j) :
    ∃ σ : GI, FixPositive σ ∧ σ w= -w ∧ σ ζ=ζ^j ∧
      ∀ i, σ (u i)=(χ i:AA)*u i := by
  classical
  letI := Fintype.ofFinite I
  have go : ∀ J : Finset I, ∃ σ : GI, FixPositive σ ∧ σ w= -w ∧ σ ζ=ζ^j ∧
      ∀ i∈J, σ (u i)=(χ i:AA)*u i := by
    intro J
    induction J using Finset.induction_on with
    | empty => exact ⟨γ,hγ,hγw,hγζ,by simp⟩
    | @insert i J hi ih =>
      obtain ⟨σ,hP,hW,hZ,hU⟩ := ih
      by_cases hnew : σ (u i)=(χ i:AA)*u i
      · refine ⟨σ,hP,hW,hZ,?_⟩
        intro l hl
        rcases Finset.mem_insert.mp hl with h|h
        · subst l; exact hnew
        exact hU l h
      have hq2 : ¬q i∣2 := (Nat.prime_dvd_prime_iff_eq (hq i) Nat.prime_two).not.mpr
        (fun h => by have hodd := Nat.odd_iff.mp (ho i); omega)
      obtain ⟨ρ,hR,hUnity,hWρ,hA⟩ := toggle smp hr hs hw hz (q i) (hq i) hq2
      have hχsq : (χ i:AA)^2=1 := by rcases hχ i with h|h <;> rw [h] <;> norm_num
      have hsz : σ z=z := hP 2 z (by norm_num) (by simpa using hz)
      have hsq : (σ (u i))^2=((χ i:AA)*u i)^2 := by
        rw [←map_pow,hu i,map_add,map_intCast,map_mul,map_intCast,hsz,
          mul_pow,hχsq,one_mul,hu i]
      have hneg := (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left hnew
      refine ⟨σ*ρ,?_,?_,?_,?_⟩
      · intro a x ha hx
        rw [AlgEquiv.mul_apply,hR a x hx,hP a x ha hx]
      · rw [AlgEquiv.mul_apply,hWρ,hW]
      · rw [AlgEquiv.mul_apply,hUnity ζ hζ,hZ]
      intro l hl
      rcases Finset.mem_insert.mp hl with h|hl
      · subst l
        have hh := hA (q i) (hq i) (c i) (e i) (u i) (hn i) (hu i)
        rw [ite_eq_left rfl] at hh
        rw [AlgEquiv.mul_apply,hh,map_neg,hneg,neg_neg]
      have hli : l≠i := fun h => hi (h ▸ hl)
      have hqi : q l≠q i := fun h => hli (hinj h)
      have hh := hA (q l) (hq l) (c l) (e l) (u l) (hn l) (hu l)
      rw [ite_eq_right hqi] at hh
      rw [AlgEquiv.mul_apply,hh,hU l hl]
  obtain ⟨σ,hP,hW,hZ,hU⟩ := go Finset.univ
  exact ⟨σ,hP,hW,hZ,fun i => hU i (Finset.mem_univ i)⟩

theorem sample_joint {I : Type*} [Finite I] {K M : ℕ} {ε m : ℚ}
    (smp : ReciprocalSums.EllipticCurves.Sample K ε m) (hM : 0<M) (q : I→ℕ)
    (hinj : Function.Injective q) (hq : ∀ i, (q i).Prime) (ho : ∀ i, Odd (q i))
    (c e χ : I→ℤ) (hn : ∀ i, (c i)^2-2*(e i)^2=(q i:ℤ))
    (hχ : ∀ i, χ i=1 ∨ χ i= -1) :
    ∃ (σ : Γ ℚ) (r s w ζ z : Ω ℚ) (u : I→Ω ℚ),
      r^2=ι ℚ m ∧ s^2=ι ℚ (1-m) ∧ w^2=2*(1+r) ∧ IsPrimitiveRoot ζ (16*M) ∧
      σ r=r ∧ σ s=s ∧ σ w= -w ∧ σ ζ=ζ^(8*M-1) ∧ z^2=2 ∧ σ z=z ∧
      (∀ i, (u i)^2=(c i:Ω ℚ)+(e i:Ω ℚ)*z) ∧
      ∀ i, σ (u i)=(χ i:Ω ℚ)*u i := by
  obtain ⟨γ,r,s,w,ζ,hr,hs,hw,hζ,hγr,hγs,hγw,hγζ,hγ⟩ := base smp hM
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (2:AA) (show 0<2 by decide)
  choose u hu using (fun i : I => IsAlgClosed.exists_pow_nat_eq
    ((c i:AA)+(e i:AA)*z) (show 0<2 by decide))
  obtain ⟨σ,hP,hW,hZ,hU⟩ := finite_signs smp q hinj hq ho c e χ hn hχ hr hs hw
    (hζ.isOfFinOrder (by omega : 16*M≠0)) hz hu γ hγ hγw hγζ
  exact ⟨σ,r,s,w,ζ,z,u,hr,hs,hw,hζ,hP m r smp.gates.1 hr,
    hP (1-m) s (sub_pos.mpr smp.gates.2.1) hs,hW,hZ,hz,
    hP 2 z (by norm_num) (by simpa using hz),hu,hU⟩

end G5.RootJoint
