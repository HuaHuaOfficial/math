import DotsCrossHRetake

/-! Restoration between arbitrary nested supports.  The list is the
set of primes of the larger support, not only the bad primes of the
chosen integral equation; multiplicities of either level are immaterial. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace DotsLift.CrossPrime.Triad.Series
open UpperHalfPlane DotsMod DotsMod.Projector
open DotsCurve.Center.Receiver.Frey DotsCurve.Center.Receiver.Frey.Loom
open DotsCurve.Center.Receiver.CM.QSeries (Allow)
open scoped Classical

variable {N T : ℕ} {m : WeierstrassCurve ℚ} {G : AddSubgroup ℂ} {t : ℂ}

lemma stream_terminal (m : WeierstrassCurve ℚ) {J T : ℕ} {b : ℕ → ℤ}
    (hj : ∀ p : ℕ, p.Prime → p∣J → p∣T)
    (hz : ∀ p : ℕ, p.Prime → p∣T → p∣J ∧ b p = 0) :
    stream m J b = stream m T 0 := by
  funext z
  unfold stream eichler eichlerDisk
  apply tsum_congr
  intro n
  have ha : a m J b n = a m T 0 n := by
    unfold a
    split
    · rfl
    refine Finset.prod_congr rfl ?_
    intro p hp
    have hpr := (Nat.mem_primeFactors.mp hp).1
    by_cases ht : p∣T
    · obtain ⟨hd,hb⟩ := hz p hpr ht
      simp only [factor,if_pos hd,if_pos ht,hb,Pi.zero_apply]
    · have hh : ¬p∣J := mt (hj p hpr) ht
      simp only [factor,if_neg hh,if_neg ht]
  simp only [coeff,ha]

lemma restore_list (hg : ∀ p : ℕ, ∀ [Fact p.Prime], p∣T → ¬p∣N →
      |pointTrace m p| + 1 < (p:ℤ))
    (hfin : ∀ M : ℕ, 0<M → stream m T 0 ∈ mild → AdditiveLaw M (stream m T 0) →
      Restores G t (stream m T 0))
    (s : List ℕ) (hp : ∀ q ∈ s, Nat.Prime q ∧ q ∣ T) :
    ∀ {J : ℕ} {b : ℕ → ℤ} {M : ℕ}, N∣J →
      (∀ p : ℕ, p.Prime → p∣J → p∣T) →
      (∀ p : ℕ, p.Prime → p∣T → p∉s → p∣J ∧ b p = 0) →
      Allow J b → (∀ p : ℕ, p.Prime → p∣J → |b p| < (p:ℤ)) →
      0<M → stream m J b ∈ mild → AdditiveLaw M (stream m J b) →
      Restores G t (stream m J b) := by
  induction s with
  | nil =>
    intro J b M _ hj hz _ _ hM hf h
    have he := stream_terminal m hj (fun p h₁ h₂ => hz p h₁ h₂ (by simp))
    rw [he] at hf h ⊢
    exact hfin M hM hf h
  | cons q s ih =>
    intro J b M hn hj hz hb hc hM hf h
    obtain ⟨hq,hqT⟩ := hp q (List.mem_cons_self ..)
    letI : Fact q.Prime := ⟨hq⟩
    have hh : |front m J b q| + |rear J q| < (q:ℤ) := by
      by_cases hqJ : q ∣ J
      · simpa [front,rear,hqJ] using hc q hq hqJ
      · have hqN : ¬q ∣ N := fun h => hqJ (h.trans hn)
        simpa [front,rear,hqJ] using hg q hqT hqN
    obtain ⟨hf',ha'⟩ := deleted q hb hf h
    refine retake q hb hh hM hf h
      (ih (fun p h' => hp p (List.mem_cons_of_mem _ h'))
        (hn.trans (dvd_mul_right _ _)) ?_ ?_ (mute_allow hb q) ?_
        (mul_pos (mul_pos hM hq.pos) hq.pos) hf' ha')
    · intro p h₁ h₂
      by_cases he : p=q
      · exact he.symm ▸ hqT
      exact hj p h₁ ((away_factor h₁ he).mp h₂)
    · intro p h₁ h₂ h₃
      by_cases he : p=q
      · subst p
        exact ⟨dvd_mul_left _ _,by simp [mute]⟩
      obtain ⟨hpJ,hbp⟩ := hz p h₁ h₂ (by simp [he,h₃])
      exact ⟨hpJ.trans (dvd_mul_right _ _),by simp [mute,he,hbp]⟩
    · intro p h₁ h₂
      by_cases he : p=q
      · have hpos : (0:ℤ) < p := by exact_mod_cast h₁.pos
        simpa [mute,he] using hpos
      simpa [mute,he] using hc p h₁ ((away_factor h₁ he).mp h₂)

theorem undo_support (hT : 0<T) (hNT : N∣T) (hs : Supports m N) (ho : OddSource m N)
    (hg : ∀ p : ℕ, ∀ [Fact p.Prime], p∣T → ¬p∣N →
      |pointTrace m p| + 1 < (p:ℤ))
    (hfin : ∀ M : ℕ, 0<M → stream m T 0 ∈ mild → AdditiveLaw M (stream m T 0) →
      Restores G t (stream m T 0)) :
    Restores G t (stream m N (recorded m)) := by
  obtain ⟨hf,M,hM,ha⟩ := ho
  refine restore_list hg hfin T.primeFactors.toList ?_ (dvd_refl N)
    (fun _ _ hp => hp.trans hNT) ?_ (allow_recorded m N) ?_ hM hf ha
  · intro p hp
    obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_toList.mp hp)
    exact ⟨h₁,h₂⟩
  · intro p h₁ h₂ h₃
    exact (h₃ (Finset.mem_toList.mpr (Nat.mem_primeFactors.mpr ⟨h₁,h₂,hT.ne'⟩))).elim
  · intro p hp hd
    letI : Fact p.Prime := ⟨hp⟩
    exact lt_of_le_of_lt (hs.bound hd) (by exact_mod_cast hp.one_lt)

end DotsLift.CrossPrime.Triad.Series
#print axioms DotsLift.CrossPrime.Triad.Series.stream_terminal
#print axioms DotsLift.CrossPrime.Triad.Series.restore_list
#print axioms DotsLift.CrossPrime.Triad.Series.undo_support
