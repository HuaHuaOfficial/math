import ReciprocalSums.QuadraticTwists.Shift
import ReciprocalSums.QuadraticTwists.MultiplierLocal

/-!
# Removing the new prime from the rational multiplier

The multiplier t is either w or w/(-ℓ), whichever has even valuation at
the companion prime. Division by -ℓ preserves old square classes, and
at every other good prime it preserves parity of the valuation.
-/
noncomputable section
namespace ReciprocalSums.Arithmetic.Twisted
open ReciprocalSums.Diophantine.Cover ReciprocalSums.Diophantine.Parity
variable {ℓ p : ℕ} [hℓ : Fact ℓ.Prime] {w t m u v : ℚ}

theorem adjust_exists (ℓ : ℕ) [h : Fact ℓ.Prime] (hw : w≠0) :
    ∃ t : ℚ, t≠0 ∧ (t=w ∨ t=w/(-(ℓ:ℚ))) ∧ E ℓ t := by
  by_cases he : E ℓ w
  · exact ⟨w,hw,Or.inl rfl,he⟩
  have hn : -(ℓ:ℚ)≠0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr h.out.ne_zero)
  refine ⟨w/(-ℓ),div_ne_zero hw hn,Or.inr rfl,?_⟩
  rw [E.div_iff h.out hw hn,E.neg,E.prime h.out h.out]
  simp [he]

theorem adjust_away [hp : Fact p.Prime] (hw : w≠0)
    (ht : t=w ∨ t=w/(-(ℓ:ℚ))) (h : p≠ℓ) (he : Even (w:ℚ_[p]).valuation) : E p t := by
  rw [Padic.valuation_ratCast] at he
  rcases ht with rfl|rfl
  · exact he
  rw [E.div_iff hp.out hw (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)),
    E.neg,E.prime hp.out hℓ.out]
  exact iff_of_true he h

theorem adjust_old [Fact p.Prime] (ht : t=w ∨ t=w/(-(ℓ:ℚ)))
    (hs : IsSquare (-(ℓ:ℚ_[p]))) (h : ReciprocalSums.Diophantine.Cover.D (m:ℚ_[p]) (w:ℚ_[p])) :
    ReciprocalSums.Diophantine.Cover.D (m:ℚ_[p]) (t:ℚ_[p]) := by
  rcases ht with rfl|rfl
  · exact h
  have hln : (ℓ:ℚ_[p])≠0 := Nat.cast_ne_zero.mpr hℓ.out.ne_zero
  have hd : -(ℓ:ℚ_[p])≠0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp hs
  have hn : z≠0 := fun he => hd (by rw [hz,he];ring)
  obtain ⟨a,b,ha,hb⟩ := h
  refine ⟨a*z,b,mul_ne_zero ha hn,?_⟩
  rw [Rat.cast_div,Rat.cast_neg,Rat.cast_natCast,mul_pow,←hz,
    show (w:ℚ_[p])/(-ℓ)*(a^2* -ℓ)=w*a^2 by field_simp]
  exact hb

theorem adjusted_D (hm : m<1) (h : Companion (1-m) m ℓ)
    (hw : w≠0) (ht : t≠0) (hc : t=w ∨ t=w/(-(ℓ:ℚ))) (he : E ℓ t)
    (hs : Scaled (1-m) w 0 u v ∨ Scaled (1-m) 0 (2*w) u v)
    (g : Everywhere (1-m) m ℓ u v) :
    ∀ (p : ℕ) [Fact p.Prime], ReciprocalSums.Diophantine.Cover.D (m:ℚ_[p]) (t:ℚ_[p]) := by
  intro p hp
  have good (ho : p≠2) (ha : ‖(m:ℚ_[p])‖=1) (hb : ‖((1-m:ℚ):ℚ_[p])‖=1) (et : E p t) :
      ReciprocalSums.Diophantine.Cover.D (m:ℚ_[p]) (t:ℚ_[p]) := by
    apply (FiveTermLocal.DRep_good_iff ho (by push_cast;ring : ((1-m:ℚ):ℚ_[p])+m=1)
      hb ha (Rat.cast_ne_zero.mpr ht)).mpr
    rw [Padic.valuation_ratCast]
    exact et
  obtain ⟨ho,hu,hv,-,-,-,hrest⟩ := h
  by_cases hq : p=ℓ
  · subst p; exact good ho hu hv he
  have hcast (a : ℚ) : Rat.castHom ℚ_[p] a=(a:ℚ_[p]) := rfl
  have hs' : Scaled ((1-m:ℚ):ℚ_[p]) w 0 u v ∨ Scaled ((1-m:ℚ):ℚ_[p]) 0 (2*w) u v := by
    rcases hs with hs|hs
    · left
      simpa only [hcast,Rat.cast_zero] using scaled_map (Rat.castHom ℚ_[p]) hs
    right
    simpa only [hcast,Rat.cast_zero,Rat.cast_mul,Rat.cast_ofNat] using scaled_map (Rat.castHom ℚ_[p]) hs
  have he' : ((1-m:ℚ):ℚ_[p])+m=1 := by push_cast;ring
  rcases hrest p hq with hsq|⟨h₂,ha,hb⟩
  · apply adjust_old hc hsq
    exact D_at_old (Rat.cast_ne_zero.mpr (sub_pos.mpr hm).ne') he'
      (Nat.cast_ne_zero.mpr hℓ.out.ne_zero) (Rat.cast_ne_zero.mpr hw) hsq hs' (g.2 p)
  apply good h₂ ha hb
  apply adjust_away hw hc hq
  exact multiplier_good h₂ ha hb (ReciprocalSums.HilbertSymbols.outside_unit hq) he'
    (Rat.cast_ne_zero.mpr hw) (hs'.imp (fun e => scale_local e (g.2 p))
      (fun e => scale_local e (g.2 p)))

end ReciprocalSums.Arithmetic.Twisted
