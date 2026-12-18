import RootCharInertia

/-! An actual inertia condition forces the squarefree representative's support
into the specified finite set. The prime 2 is covered, not added as an exception. -/
noncomputable section
open scoped Classical NumberField
namespace G5.RootChar
open G5.AstraFrob

theorem root_ne_zero {n : ℤ} {r : ZI} (hn : n≠0) (hr : r^2=(n:ZI)) : r≠0 := by
  intro h
  have hz : (n:ZI)=0 := hr.symm.trans (by simp [h])
  exact hn (Int.cast_eq_zero.mp hz)

theorem neg_root_ne {r : ZI} (hr : r≠0) : -r≠r := by
  intro h
  have hz : (2:ZI)*r=0 := by linear_combination -h
  exact (mul_ne_zero (by norm_num : (2:ZI)≠0) hr) hz

theorem Represents.flip {φ : BitChar} {n : ℤ} {r : ZI} (h : Represents φ n r)
    {σ : GI} (hσ : φ σ≠1) : σ • r= -r :=
  (int_root_sign h.1 σ).resolve_left (mt (h.2 σ).mpr hσ)

theorem Represents.support {φ : BitChar} {n : ℤ} {r : ZI}
    (h : Represents φ n r) (hn : n≠0) (hs : Squarefree n.natAbs)
    {τ : GI} (hτ : φ τ≠1) (S : Finset ℕ)
    (hS : ∀ p : ℕ,p.Prime → p∉S → ∀ σ : GI,AtInertia p σ → φ σ=1) :
    ∀ p : ℕ,p.Prime → p∣n.natAbs → p∈S := by
  intro p hp hpn
  by_contra hps
  have hd : (p:ℤ)∣n := Int.natAbs_dvd_natAbs.mp (by simpa using hpn)
  obtain ⟨σ,hσ,he⟩ := refine_to_inertia hs hp hd h.1 (h.flip hτ)
  have hf := (h.2 σ).mp (hS p hp hps σ hσ)
  exact neg_root_ne (root_ne_zero hn h.1) (he.symm.trans hf)

theorem finite_support (φ : BitChar) (hφ : Continuous φ) (S : Finset ℕ)
    (hS : ∀ p : ℕ,p.Prime → p∉S → ∀ σ : GI,AtInertia p σ → φ σ=1) :
    ∃ n : ℤ,n≠0 ∧ Squarefree n.natAbs ∧
      (∀ p : ℕ,p.Prime → p∣n.natAbs → p∈S) ∧ ∃ r : ZI,Represents φ n r := by
  by_cases h0 : ∀ σ : GI,φ σ=1
  · refine ⟨1,by norm_num,by norm_num,?_,1,by norm_num,?_⟩
    · intro p hp hd
      exact (hp.not_dvd_one hd).elim
    · intro σ
      simp [h0 σ]
  push_neg at h0
  obtain ⟨τ,hτ⟩ := h0
  obtain ⟨n,hn,hs,r,hr⟩ := representative φ hφ
  exact ⟨n,hn,hs,hr.support hn hs hτ S hS,r,hr⟩

theorem natAbs_cases {n : ℤ} {m : ℕ} (h : n.natAbs=m) : n=(m:ℤ) ∨ n= -(m:ℤ) := by
  apply abs_eq_abs.mp
  simpa only [Int.natCast_natAbs,abs_of_nonneg (Int.natCast_nonneg m)] using
    congrArg (fun a : ℕ ↦ (a:ℤ)) h

theorem same_square_flip {r s : ZI} (he : r^2=s^2) {g : GI} (hg : g • s= -s) :
    g • r= -r := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · rwa [h]
  · rw [h,smul_neg,hg]

theorem same_square_fixed {r s : ZI} (he : r^2=s^2) (g : GI) (hg : g • s=s) :
    g • r=r := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · rwa [h]
  · rw [h,smul_neg,hg]

theorem Represents.one {φ : BitChar} {r : ZI} (h : Represents φ 1 r) :
    ∀ σ : GI,φ σ=1 := by
  intro σ
  apply (h.2 σ).mpr
  apply same_square_fixed (s:=1) (by simpa using h.1) σ
  exact smul_one σ

end G5.RootChar
#print axioms G5.RootChar.finite_support
#print axioms G5.RootChar.Represents.one
