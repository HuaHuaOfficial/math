import DotsGoodHecke

/-! Red65. Infinitesimal good-prime eigenpackets are enough. The
correction at each good prime is an arbitrary translation plus a
possibly different torsion error. Neither an Eichler series nor a
bad-prime characteristic polynomial is required as input. -/
set_option autoImplicit false
set_option maxHeartbeats 810000
noncomputable section

namespace DotsMod.Projector
open DotsCurve.Center.Receiver.CM.QSeries
open DotsCurve.TateImage DotsCurve.Center.Receiver.CM.Return.Landing
open UpperHalfPlane Filter
open scoped Classical Topology MatrixGroups

variable {F : ℍ → ℂ} {b : ℕ → ℂ} {m : ℚ} {M N q : ℕ} {c : ℂ}

def Away (m : ℚ) (N : ℕ) (b : ℕ → ℂ) : Prop :=
  ∀ q : ℕ, ∀ [Fact q.Prime], ¬q∣N → ∀ n : ℕ, n≠0 → wave m q b n = 0

theorem Away.read (hN : 1<N) (hb : Away m N b) (hc : b 1=c) :
    agrees m N c b := by
  have hstd : agrees m N 1 (fun n => (euler m n:ℂ)/n) :=
    fun _ _ => (one_mul _).symm
  intro n hn
  have he := hstd.read hN n
  rw [ite_eq_left hn,one_mul] at he
  rw [he]
  clear he hstd
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n=1
    · subst n
      simp [hc,coeff,a_one]
    have hn' : n≠0 := by intro h; rw [h,Nat.coprime_zero_right] at hn;omega
    obtain ⟨p,hp,hd⟩ := Nat.ne_one_iff_exists_prime_dvd.mp h
    have hpN : ¬p ∣ N := fun h => hp.not_dvd_one (hn.gcd_eq_one ▸ Nat.dvd_gcd h hd)
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨t,rfl⟩ := hd
    have ht := right_ne_zero_of_mul hn'
    have htpos := Nat.pos_of_ne_zero ht
    have hlt : t < p*t := by nlinarith [hp.two_le]
    have hi (k : ℕ) (hk : k∣t) : b k = c * coeff m (N^2) 0 k := by
      apply ih k (lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero ht) hk) hlt)
      apply Nat.coprime_of_dvd
      intro r hr hrN hrk
      exact hr.not_dvd_one (hn.gcd_eq_one ▸ Nat.dvd_gcd hrN
        ((hrk.trans hk).trans (dvd_mul_left _ _)))
    have h₁ := hb p hpN t ht
    have h₂ := primitive_relation m 0
      (show ¬p ∣ N^2 from fun h => hpN (hp.dvd_of_dvd_pow h)) t
    unfold wave at h₁
    rw [hi t (dvd_refl _)] at h₁
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p:ℂ)≠0)
    by_cases he : p∣t
    · rw [ite_eq_left he,hi (t/p) ⟨p,(Nat.div_mul_cancel he).symm⟩] at h₁
      rw [ite_eq_left he] at h₂
      linear_combination h₁-c*h₂
    · rw [ite_eq_right he] at h₁ h₂
      linear_combination h₁-c*h₂

variable {A : Type*} [AddCommGroup A] {L : PeriodPair} {U : ℂ →+ A}

/-- Only a cusp germ is tested; no choice of a lift for the translation.
The positive multiple may depend on the good prime. -/
def Eigen (m : ℚ) (N : ℕ) (J : ℍ → A) : Prop :=
  ∀ q : ℕ, ∀ [Fact q.Prime], ¬q∣N → ∃ (r : ℕ) (V : A), r ≠ 0 ∧
    ∀ᶠ z : ℍ in atImInfty, r • ((∑ i, J (node q i z)) - pointTrace m q • J z) = V

theorem series.scaled (h : series b F) (r : ℕ) :
    series (fun n => (r:ℂ)*b n) (fun z => r • F z) := by
  intro z
  simpa only [nsmul_eq_mul,mul_assoc] using (h z).mul_left (r:ℂ)

theorem Eigen.away (hk : ∀ z, U z = 0 ↔ z ∈ L.lattice)
    (h : Eigen m N (fun z => U (F z))) (hb : series b F) :
    Away m N b := by
  intro q hq hN n hn
  obtain ⟨r,V,hr,he⟩ := h q hN
  have hs : ∀ᶠ z : ℍ in atImInfty, U (r • defect m q F z) = V := by
    filter_upwards [he] with z hz
    rw [map_nsmul,defect,map_sub,map_sum,map_zsmul]
    exact hz
  obtain ⟨z₀,hz₀⟩ := hs.exists
  have hd : ∀ᶠ z : ℍ in atImInfty, r • defect m q F z - r • defect m q F z₀ ∈ L.lattice := by
    filter_upwards [hs] with z hz
    rwa [←hk,map_sub,hz₀,sub_eq_zero]
  exact (mul_eq_zero.mp (((hb.hecke m q).scaled r).rigid L hd hn)).resolve_left
    (Nat.cast_ne_zero.mpr hr)

def Invariant (M : ℕ) (J : ℍ → A) : Prop :=
  ∀ γ : SL(2,ℤ), (M:ℤ) ∣ γ 1 0 → ∀ z : ℍ, J (γ • z) = J z

theorem Invariant.project (hk : ∀ z, U z = 0 ↔ z ∈ L.lattice)
    (hN : 1<N) (hm : M∣N) (h : Invariant M (fun z => U (F z)))
    (hb : series b F) (hc : b 1 = c) (he : Eigen m N (fun z => U (F z))) :
    law (N^2) L.lattice.toAddSubgroup (fun z => arg m (N^2) 0 ((N:ℂ)*c) z) := by
  have hL : law M L.lattice.toAddSubgroup F := by
    intro γ hg z
    exact (hk _).mp (by rw [map_sub,sub_eq_zero];exact h γ hg z)
  exact hL.good hN hm hb ((he.away hk hb).read hN hc)

end DotsMod.Projector
#print axioms DotsMod.Projector.Away.read
#print axioms DotsMod.Projector.Eigen.away
#print axioms DotsMod.Projector.Invariant.project