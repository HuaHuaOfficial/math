import DotsParity

/-! Squarefree rational representatives, two-way elimination by a single
finite family of probes, and Jacobi reciprocity. No Selmer theorem used. -/

namespace DotsProbe
open DotsParity
open scoped NumberTheorySymbols

variable {d Q n p q : ℕ} {z : ℤ} {a : ℚ} {G : ℕ → Prop}

/-- CP12's prime-by-prime multiplication principle with a public interface. -/
theorem all_jacobi (z : ℤ) (n : ℕ) (hn : n≠0)
    (h : ∀ p : ℕ, p.Prime → p∣n → J(z | p)=1) : J(z | n)=1 := by
  induction n using Nat.recOnMul with
  | zero => exact (hn rfl).elim
  | one => exact jacobiSym.one_right _
  | prime p hp => exact h p hp (dvd_refl p)
  | mul i j hi hj =>
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
    rw [jacobiSym.mul_right' _ h₁ h₂,
        hi h₁ (fun p hp hd => h p hp (dvd_mul_of_dvd_left hd _)),
        hj h₂ (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd _)),one_mul]

theorem QR (hn : n%4=1) (hd : ¬2∣d) : J(d | n)=J(n | d) := by
  exact jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega)) hn

theorem QRneg (hn : n%4=1) (z : ℤ) : J(-z | n)=J(z | n) := by
  rw [jacobiSym.neg _ (Nat.odd_iff.mpr (by omega : n%2=1)),
    ZMod.χ₄_nat_one_mod_four hn,one_mul]

theorem QRpole (h : (p*n)%4=1) : J(p | n)=J(-(n:ℤ) | p) := by
  have hh := (Nat.mul_mod p n 4).symm.trans h
  have he : p%4=1 ∧ n%4=1 ∨ p%4=3 ∧ n%4=3 := by
    have hg : ∀ u v : Fin 4, (u.val*v.val)%4=1 →
        u.val=1 ∧ v.val=1 ∨ u.val=3 ∧ v.val=3 := by decide
    exact hg ⟨_,Nat.mod_lt p (by decide)⟩ ⟨_,Nat.mod_lt n (by decide)⟩ hh
  rcases he with ⟨hp,hn⟩|⟨hp,hn⟩
  · rw [QRneg hp,QR hn (by omega)]
  · rw [jacobiSym.neg _ (Nat.odd_iff.mpr (by omega : p%2=1)),
      ZMod.χ₄_nat_three_mod_four hp,jacobiSym.quadratic_reciprocity_three_mod_four hp hn,
      neg_one_mul]

theorem QR_square (hn : n%4=1) (hs : Squarefree n) (hd : ¬2∣d)
    (h : ∀ p : ℕ, ∀ [Fact p.Prime], p∣d → Sq p n) : J(d | n)=1 := by
  rw [QR hn hd]
  refine all_jacobi _ _ (fun he => hd (he ▸ dvd_zero _)) ?_
  intro p hp hp'
  let _ : Fact p.Prime := ⟨hp⟩
  have hx := h p hp'
  have hu := (E.squarefree hp hs).mp hx.even
  exact (Sq.iff_jacobi_nat (fun he => hd (he ▸ hp')) hu).mp hx

theorem QR_signed (hn : n%4=1) (hs : Squarefree n) (hd : ¬2∣d)
    (h : ∀ p : ℕ, ∀ [Fact p.Prime], p∣d → Sq p n) (hz : z.natAbs∣d) :
    J(z | n)=1 := by
  have he : J((z.natAbs:ℤ) | n)=1 := QR_square hn hs (fun he => hd (dvd_trans he hz))
    (fun p _ hp => h p (dvd_trans hp hz))
  rw [Int.natCast_natAbs] at he
  rcases le_total 0 z with hv|hv
  · rwa [abs_of_nonneg hv] at he
  · rwa [abs_of_nonpos hv,QRneg hn] at he

/-- Candidate signed squarefree integer on the old support. -/
def Old (d : ℕ) (z : ℤ) : Prop := z≠0 ∧ Squarefree z.natAbs ∧ z.natAbs∣d

/-- A fresh prime may be required to have additional arithmetic properties G. -/
def Fresh (d : ℕ) (G : ℕ → Prop) : Prop :=
  ∀ z : ℤ, z≠0 → Squarefree z.natAbs → z.natAbs∣d → ¬IsSquare (z:ℚ) →
  ∀ M : ℕ, 0<M → ∃ q : ℕ, q.Prime ∧ q≠2 ∧ ¬q∣M ∧ J(z | q)= -1 ∧ G q

/-- Every nontrivial column of a running collection of probes
is detected by some signed old representative. -/
def Dual (d Q : ℕ) : Prop :=
  ∀ n : ℕ, n∣Q → n≠1 → ∃ z : ℤ, Old d z ∧ J(z | n)= -1

def Pass (Q : ℕ) (z : ℤ) : Prop := ∀ q : ℕ, q.Prime → q∣Q → J(z | q)=1

theorem Pass.shrink {M : ℕ} (h : Pass Q z) (hM : M∣Q) : Pass M z :=
  fun q hp hd => h q hp (dvd_trans hd hM)

theorem Dual.extend (h : Dual d Q) (hp : q.Prime) (hQ : Q≠0)
    (hz : Old d z) (hpz : Pass Q z) (hneg : J(z | q)= -1) :
    Dual d (q*Q) := by
  intro n hn hn'
  by_cases hq : q∣n
  · obtain ⟨r,rfl⟩ := hq
    have hr : r∣Q := (Nat.mul_dvd_mul_iff_left hp.pos).mp hn
    have hr₀ := ne_zero_of_dvd_ne_zero hQ hr
    refine ⟨z,hz,?_⟩
    rw [jacobiSym.mul_right' _ hp.ne_zero hr₀,hneg,
      all_jacobi z r hr₀ (hpz.shrink hr),mul_one]
  exact h n ((hp.coprime_iff_not_dvd.mpr hq).symm.dvd_of_dvd_mul_left hn) hn'

/-- Each step strictly decreases the remaining *finite* candidate set,
not an unbounded search over rational points. -/
structure Seed (d Q : ℕ) (G : ℕ → Prop) : Prop where
  free : Squarefree Q
  odd : ¬2∣Q
  cop : d.Coprime Q
  good : ∀ q : ℕ, q.Prime → q∣Q → G q
  dual : Dual d Q

theorem Seed.one (d : ℕ) (G : ℕ → Prop) : Seed d 1 G := by
  refine ⟨squarefree_one,by decide,Nat.coprime_one_right _,?_,?_⟩
  · intro q hq hq'
    exact (hq.not_dvd_one hq').elim
  · intro n hn hn'
    exact (hn' (Nat.eq_one_of_dvd_one hn)).elim

theorem Seed.extend (h : Seed d Q G) (hp : q.Prime) (ho : q≠2)
    (hf : ¬q∣d*Q) (hg : G q) (hz : Old d z) (hpz : Pass Q z)
    (hneg : J(z | q)= -1) : Seed d (q*Q) G := by
  obtain ⟨hd,hQ⟩ := not_or.mp (hp.dvd_mul.not.mp hf)
  refine ⟨Nat.squarefree_mul_iff.mpr ⟨hp.coprime_iff_not_dvd.mpr hQ,hp.squarefree,h.free⟩,
    ?_,Nat.coprime_mul_iff_right.mpr ⟨(hp.coprime_iff_not_dvd.mpr hd).symm,h.cop⟩,
    ?_,h.dual.extend hp h.free.ne_zero hz hpz hneg⟩
  · rw [Nat.prime_two.dvd_mul,Nat.prime_dvd_prime_iff_eq Nat.prime_two hp]
    exact not_or.mpr ⟨ho.symm,h.odd⟩
  · intro r hr hd'
    rcases hr.dvd_mul.mp hd' with he|he
    · rwa [(Nat.prime_dvd_prime_iff_eq hr hp).mp he]
    exact h.good _ hr he

structure Probes (d Q : ℕ) (G : ℕ → Prop) : Prop extends Seed d Q G where
  separates : ∀ z : ℤ, Old d z → Pass Q z → IsSquare (z:ℚ)

theorem exists_probes (hd : 0<d) (hf : Fresh d G) : ∃ Q : ℕ, Probes d Q G := by
  classical
  let candidates : ℕ → Finset ℤ := fun N =>
    (Finset.Icc (-(d:ℤ)) (d:ℤ)).filter (fun z => Old d z ∧ ¬IsSquare (z:ℚ) ∧ Pass N z)
  have hmin : ∃ k : ℕ, ∃ N : ℕ, Seed d N G ∧ (candidates N).card=k :=
    ⟨_,1,Seed.one d G,rfl⟩
  obtain ⟨N,hN,hcard⟩ := Nat.find_spec hmin
  refine ⟨N,hN,?_⟩
  intro z hz hpz
  by_contra hns
  obtain ⟨q,hq,ho,hf',he,hg⟩ := hf z hz.1 hz.2.1 hz.2.2 hns (d*N)
    (Nat.mul_pos hd (Nat.pos_of_ne_zero hN.free.ne_zero))
  have h' := hN.extend hq ho hf' hg hz hpz he
  have hstrict : candidates (q*N) ⊂ candidates N := by
    constructor
    · intro u hu
      obtain ⟨hi,ha,hb,hc⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨hi,ha,hb,hc.shrink (dvd_mul_left _ _)⟩
    · intro he'
      have hzd := Nat.le_of_dvd hd hz.2.2
      have hmem : z∈candidates N :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),hz,hns,hpz⟩
      have hh := (Finset.mem_filter.mp (he' hmem)).2.2.2 q hq (dvd_mul_right _ _)
      omega
  have hlt := Finset.card_lt_card hstrict
  have hh := Nat.find_min' hmin (m:=(candidates (q*N)).card) ⟨_,h',rfl⟩
  omega

theorem Probes.rational (h : Probes d Q G)
    (ha : a≠0) (hs : ∀ p : ℕ, p.Prime → ¬p∣d → E p a)
    (ht : ∀ p : ℕ, ∀ [Fact p.Prime], p∣Q → Sq p a) : IsSquare a := by
  obtain ⟨z,hz,hf,hr,he⟩ := signed_rep ha
  have hd : z.natAbs∣d := by
    refine dvd_support hf (fun p hp hpd => ?_)
    by_contra hn
    have hi : (p:ℤ)∣z := by
      simpa only [Int.natCast_natAbs,dvd_abs] using (Int.natCast_dvd_natCast.mpr hpd)
    exact ((he p hp).mp hi) (hs p hp hn)
  have hu : Old d z := ⟨hz,hf,hd⟩
  have hb : Pass Q z := by
    intro p hp hq
    let _ : Fact p.Prime := ⟨hp⟩
    have hu' : ¬(p:ℤ)∣z := fun h' =>
      (he p hp).mp h' (hs p hp (coprime_free hp h.cop.symm hq))
    have hsq : Sq p z := Sq.div_cancel ha (Sq.of_rat _ hr) (ht p hq)
    exact (Sq.iff_jacobi (fun he' => h.odd (he' ▸ hq)) hu').mp hsq
  have hz' : (z:ℚ)≠0 := by exact_mod_cast hz
  simpa only [div_mul_cancel₀ _ hz'] using hr.mul (h.separates z hu hb)

theorem Probes.column (h : Probes d Q G) (hd : ¬2∣d)
    (hn : n%4=1) (hs : Squarefree n) (hdv : n∣Q)
    (ht : ∀ p : ℕ, ∀ [Fact p.Prime], p∣d → Sq p n) : n=1 := by
  by_contra hx
  obtain ⟨z,hz,hj⟩ := h.dual n hdv hx
  have he := QR_signed hn hs hd ht hz.2.2
  omega

end DotsProbe
#print axioms DotsProbe.QRpole
#print axioms DotsProbe.QR_square
#print axioms DotsProbe.QR_signed
#print axioms DotsProbe.exists_probes
#print axioms DotsProbe.Probes.rational
#print axioms DotsProbe.Probes.column
