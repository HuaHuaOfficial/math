import ReciprocalSums.Diophantine.Selected

/-! The two shifts, the odd character at the old sign place, and
    the right-hand Jacobi symbol forced by just one nonsquare residue. -/
namespace ReciprocalSums.Diophantine.Choice
open ReciprocalSums.Diophantine.Parity ReciprocalSums.Diophantine.Selected ReciprocalSums.Diophantine.Signs
open scoped NumberTheorySymbols BigOperators
variable {K H R L A p q X Y M d Q : ℕ}

private theorem no_square (hL : 19 ≤ L) (hl : L%4=3)
    (ha : 0<A) (hu : A≤144) (hav : 16∣A) (he : L^2=H+A) : ¬IsSquare H := by
  rintro ⟨s,hs⟩
  have hls : s < L := by nlinarith
  let x := L-s
  let y := L+s
  have hx : 0<x := by unfold x;omega
  have hy : 0<y := by unfold y;omega
  have hsum : x+y=2*L := by unfold x y;omega
  have hprod : x*y=A := by
    have heq : x+s=L := by unfold x;omega
    unfold y
    nlinarith
  have h6 : (x%16+y%16)%8=6 := by omega
  have h0 : (x%16*(y%16))%16=0 := by rw [← Nat.mul_mod,hprod];omega
  have hres : ∀ i j : Fin 16, (i.val+j.val)%8=6 → (i.val*j.val)%16=0 →
      (i.val=0 ∨ 6 ≤ i.val) ∧ (j.val=0 ∨ 6 ≤ j.val) := by decide
  have hxy := hres ⟨x%16,by omega⟩ ⟨y%16,by omega⟩ h6 h0
  change (x%16=0 ∨ 6≤x%16) ∧ (y%16=0 ∨ 6≤y%16) at hxy
  have hx6 : 6≤x := by omega
  have hy6 : 6≤y := by omega
  zify at hx6 hy6 hsum hprod hu hL
  nlinarith [mul_nonneg (sub_nonneg.mpr hx6) (sub_nonneg.mpr hy6)]

private theorem sign_prime (hk : 32≤K) (he : H=R*(K-1))
    (hH : H%8=1) (hns : ¬IsSquare H) (ht : ∃ a : ℕ, 0<a ∧ a≤5 ∧ K-R=a^2) :
    ∃ p, p.Prime ∧ p∣H ∧ Odd (H.factorization p) ∧ ¬p∣K := by
  by_contra! hno
  obtain ⟨a,b,ha,hb,hab,hfree⟩ := Nat.sq_mul_squarefree_of_pos (show 0<H by omega)
  have hdiv : a∣K := by
    apply dvd_support hfree
    intro p hp hd
    apply hno p hp ((hab ▸ dvd_mul_of_dvd_right hd (b^2) : p∣H))
    rw [← hab,Nat.factorization_mul (pow_ne_zero _ hb.ne') ha.ne',Nat.factorization_pow,
        Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
        Nat.factorization_eq_one_of_squarefree hfree hp hd,Nat.odd_iff]
    omega
  have hH' : a∣R*(K-1) := he ▸ hab ▸ dvd_mul_left _ _
  have hR' : a∣R := by
    rw [Nat.dvd_add_iff_right hH',show R*(K-1)+R=R*K by
      rw [← Nat.mul_succ, show (K-1).succ=K by omega]]
    exact dvd_mul_of_dvd_right hdiv _
  obtain ⟨c,hc,hc5,hc2⟩ := ht
  have hd : a∣c := (hfree.dvd_pow_iff_dvd (by decide : 2≠0)).mp
      (hc2 ▸ Nat.dvd_sub hdiv hR')
  have ha5 : a≤5 := (Nat.le_of_dvd hc hd).trans hc5
  have hmod : (b%8) ^ 2 * a % 8 = 1 := by
    rw [← hab,Nat.mul_mod,Nat.pow_mod] at hH
    rw [Nat.mul_mod]
    exact hH
  have hcheck : ∀ i : Fin 8, ∀ j : Fin 6, (i.val^2*j.val)%8=1 → j.val=1 := by decide
  have ha1 : a=1 := hcheck ⟨b%8,by omega⟩ ⟨a,by omega⟩ hmod
  apply hns
  exact ⟨b,by simpa [ha1,pow_two] using hab.symm⟩

structure Shift (K R q p : ℕ) : Prop where
  shift : ∃ c : ℤ, c^2+R=K ∧ 2*c+K=15+R
  h8 : (R*(K-1))%8=1
  hq : ¬q∣R*(K-1)
  pp : p.Prime
  pd : p∣R*(K-1)
  po : Odd ((R*(K-1)).factorization p)
  pk : ¬p∣K

theorem exists_shift (hk : 32≤K) (h4 : 4∣K) (hq : q.Prime) (hq7 : 7≤q)
    (hqu : ¬q∣K*(K-1)) : ∃ R p : ℕ, Shift K R q p := by
  have sel : ∃ R, (R=K-9 ∨ R=K-25) ∧ ¬q∣R := by
    by_cases hd : q∣K-9
    · refine ⟨K-25,.inr rfl,fun h => ?_⟩
      have h2 := hq.dvd_of_dvd_pow (show q∣2^4 by
        simpa only [show K-9-(K-25)=16 by omega,show 2^4=(16:ℕ) by decide] using Nat.dvd_sub hd h)
      have := Nat.le_of_dvd (by decide : 0<2) h2
      omega
    · exact ⟨K-9,.inl rfl,hd⟩
  obtain ⟨R,hR,hr⟩ := sel
  have hk4 : K%4=0 := Nat.mod_eq_zero_of_dvd h4
  have h8 : (R*(K-1))%8=1 := by
    rw [Nat.mul_mod, show R%8=(K-1)%8 by omega]
    have hx : (K-1)%8=3 ∨ (K-1)%8=7 := by omega
    rcases hx with h | h <;> rw [h]
  have hs : ¬IsSquare (R*(K-1)) ∧ (∃ a : ℕ, 0<a ∧ a≤5 ∧ K-R=a^2) ∧
      (∃ c : ℤ, c^2+R=K ∧ 2*c+K=15+R) := by
    rcases hR with h | h
    · refine ⟨no_square (L:=K-5) (A:=16) (by omega) (by omega)
        (by decide) (by decide) (by decide) ?_,⟨3,by decide,by decide,by omega⟩,
        ⟨3,by norm_num;omega,by omega⟩⟩
      nlinarith [show R+4=K-5 by omega,show K-1=K-5+4 by omega]
    · refine ⟨no_square (L:=K-13) (A:=144) (by omega) (by omega)
        (by decide) (by decide) (by decide) ?_,⟨5,by decide,by decide,by omega⟩,
        ⟨-5,by norm_num;omega,by omega⟩⟩
      nlinarith [show R+12=K-13 by omega,show K-1=K-13+12 by omega]
  obtain ⟨p,hp,hpd,hpo,hpk⟩ := sign_prime hk (R:=R) rfl h8 hs.1 hs.2.1
  exact ⟨R,p,hs.2.2,h8,fun h => (hq.dvd_mul.mp h).elim hr
    (fun he => hqu (dvd_mul_of_dvd_right he _)),hp,hpd,hpo,hpk⟩

private theorem one_bad {n : ℕ} (hp : p.Prime) (hn : n≠0)
    (h : ∀ u : ℕ, u.Prime → u∣n → u≠p → (Y:ZMod u)=1) :
    J(Y | n)=J(Y | p)^n.factorization p := by
  induction n using Nat.recOnMul with
  | zero => exact (hn rfl).elim
  | one => simp
  | prime r hr =>
    by_cases he : r=p
    · subst r
      rw [hp.factorization_self,pow_one]
    · have hj : J(Y | r)=J(1 | r) := by
        apply jcongr hr
        push_cast
        exact h r hr (dvd_refl _) he
      rw [hj,jacobiSym.one_left,Nat.factorization_eq_zero_of_not_dvd
        (fun hd => he ((Nat.prime_dvd_prime_iff_eq hp hr).mp hd).symm),pow_zero]
  | mul a b ha hb =>
    obtain ⟨ha0,hb0⟩ := mul_ne_zero_iff.mp hn
    rw [jacobiSym.mul_right' _ ha0 hb0,
      ha ha0 (fun r hr hd => h r hr (dvd_mul_of_dvd_left hd _)),
      hb hb0 (fun r hr hd => h r hr (dvd_mul_of_dvd_right hd _)),
      Nat.factorization_mul ha0 hb0,Finsupp.add_apply,pow_add]

theorem Shift.symbols (s : Shift K R q p) (hm0 : M≠0) (hMK : M∣K)
    (hm : M∣d) (hh : R*(K-1)∣d)
    (hy : J(Y | p)= -1) (h : ∀ u : ℕ, u.Prime → u∣d → u≠p → (Y:ZMod u)=1) :
    J(Y | M)=1 ∧ J(Y | R*(K-1))= -1 := by
  constructor
  · rw [one_bad s.pp hm0 (fun u hu hd => h u hu (dvd_trans hd hm)),
        Nat.factorization_eq_zero_of_not_dvd (fun hd => s.pk (dvd_trans hd hMK)),pow_zero]
  · have h8 := s.h8
    rw [one_bad s.pp (show R*(K-1)≠0 by omega) (fun u hu hd => h u hu (dvd_trans hd hh)),
        hy,s.po.neg_one_pow]
end ReciprocalSums.Diophantine.Choice
