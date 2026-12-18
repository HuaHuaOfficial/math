import AstraShearStep

/-! Every positive power still has a nonzero leading direction.
    This includes the powers in an arbitrary finite-index subgroup. -/
set_option autoImplicit false
namespace G5.AstraShear
variable {M G : Type*} [AddCommGroup M] [Group G] {p q : M}
variable {ρ : G →* End M} {g : G}

theorem square_formula {R : Type*} [Ring R] {φ : G →* R}
    (k : ℕ) {A : R} (hg : φ g = 1 + (2*k) • A) :
    φ (g^2) = 1 + ((2*k)*2) • (A+k • (A*A)) := by
  rw [sq,map_mul,hg,expand_mul,smul_add,smul_smul,add_assoc]
  rw [← add_smul,← two_mul, Nat.mul_comm 2 (2*k),Nat.mul_assoc (2*k) 2 k]

theorem first (f : Frame p q) (hfix : FixedTwo ρ) {P Q : M}
    (hP : P+P=p) (hQ : Q+Q=q) (hp : ρ g P=P+q) (hq : ρ g Q=Q) :
    Shear ρ p q (g^2) := by
  obtain ⟨A,hA⟩ := divide f (ρ g-1) (by
    intro x hx
    rw [sub_eval,hfix g x hx,AddMonoid.End.one_apply,sub_self])
  have h₁ : A p=q := by
    rw [← hP,map_add,← two_smul ℕ,← scale_apply,hA,sub_eval,hp,AddMonoid.End.one_apply,
      add_sub_cancel_left]
  have h₂ : A q=0 := by
    rw [← hQ,map_add,← two_smul ℕ,← scale_apply,hA,sub_eval,hq,AddMonoid.End.one_apply,sub_self]
  have hg : ρ g=1+(2*1:ℕ) • A := by rw [mul_one,hA,add_sub_cancel]
  refine ⟨2,_,le_rfl,square_formula 1 hg,0,.inl rfl,?_,?_⟩ <;>
    simp [compose_apply,h₁,h₂]

theorem square (f : Frame p q) (hfix : FixedTwo ρ) (hg : Shear ρ p q g) :
    Shear ρ p q (g^2) := by
  obtain ⟨r,F,hr,hg,hF⟩ := hg
  obtain ⟨s,rfl⟩ : ∃ s, r=s+2 := ⟨r-2,by omega⟩
  have he : (2^(s+2):ℕ) = 2*(2*2^s) := by rw [pow_succ',pow_succ']
  rw [he] at hg
  have hh := square_formula (2*2^s) hg
  rw [← he,← pow_succ,← smul_smul] at hh
  refine ⟨s+2+1,_,by omega,hh,?_⟩
  have := leading_correct f hfix hF ((2^s:ℕ) • (F*F)) 1
  simpa only [map_one,mul_one] using this

theorem accumulate {R : Type*} [Ring R] {x A : R} (d : ℕ) (h : x=1+d • A) (Y : R) :
    x+d • Y=1+d • (A+Y) := by rw [smul_add,← add_assoc,← h]

theorem positive_power_formula (hfix : FixedTwo ρ) {d : ℕ} {F : End M}
    (hg : ρ g=1+d • F) (n : ℕ) :
    ∃ A : End M, ρ (g^n)=1+d • A ∧ ∀ x : M, x+x=0 → A x=n • F x := by
  induction n with
  | zero => exact ⟨0,by simp,by intro x _; simp⟩
  | succ n ih =>
    obtain ⟨A,hA,ha⟩ := ih
    refine ⟨A + ρ (g^n)*F,?_,?_⟩
    · rw [pow_succ,map_mul,hg,mul_add,mul_one,mul_smul_comm]
      exact accumulate d hA _
    · intro x hx
      have hFx : F x+F x=0 := by rw [← map_add,hx,map_zero]
      rw [add_eval,ha x hx,compose_apply,hfix _ _ hFx,succ_nsmul]

theorem odd_power (f : Frame p q) (hfix : FixedTwo ρ) (hg : Shear ρ p q g)
    {n : ℕ} (hn : Odd n) : Shear ρ p q (g^n) := by
  obtain ⟨r,F,hr,hg,S,hS,hp,hq⟩ := hg
  obtain ⟨A,hA,ha⟩ := positive_power_formula hfix hg n
  have aux (x : M) (hx : x+x=0) : A x=F x := by
    rw [ha x hx,← map_nsmul]
    obtain ⟨k,hk⟩ := hn
    rw [hk,add_smul,mul_comm 2 k,← smul_smul,two_smul,hx,smul_zero,one_smul,zero_add]
  exact ⟨r,A,hr,hA,S,hS,(aux p f.p2).trans hp,(aux q f.q2).trans hq⟩

theorem positive_power (f : Frame p q) (hfix : FixedTwo ρ) (hg : Shear ρ p q g)
    {n : ℕ} (hn : 0<n) : Shear ρ p q (g^n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨k,rfl⟩|ho
    · rw [← mul_two,pow_mul]
      exact square f hfix (ih k (by omega) (by omega))
    exact odd_power f hfix hg ho

end G5.AstraShear
#print axioms G5.AstraShear.first
#print axioms G5.AstraShear.positive_power

