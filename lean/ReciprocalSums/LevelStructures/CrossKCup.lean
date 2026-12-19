import ReciprocalSums.LevelStructures.CrossKOrbit
import ReciprocalSums.LevelStructures.CrossKActual
import ReciprocalSums.WeilPairing.Binary
import ReciprocalSums.Descent.LocalSpin

/-! The actual pairing e₂, and local splittings on all conjugate
embeddings of the simultaneous Kummer charts. -/
noncomputable section
set_option maxHeartbeats 1800000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Ω ι emb_zero closureMap over_base)
open ReciprocalSums.EllipticCurves (Site atSite placeMap)
open G5.CTSk ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.WeilPairing (twistedMap)
open ReciprocalSums.WeilPairing.Descent (Split)
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass (localValue)
open scoped Classical

private theorem binary_det (u v x y : ℤˣ) :
    ((if u=1 then 0 else 1 : ZMod 2)*(if y=1 then 0 else 1)+
      (if v=1 then 0 else 1)*(if x=1 then 0 else 1)) ≠ 0 ↔
        ¬(u=1 ∧ v=1) ∧ ¬(x=1 ∧ y=1) ∧ ¬(u=x ∧ v=y) := by
  rcases Int.units_eq_one_or u with rfl|rfl <;>
    rcases Int.units_eq_one_or v with rfl|rfl <;>
      rcases Int.units_eq_one_or x with rfl|rfl <;>
        rcases Int.units_eq_one_or y with rfl|rfl <;> decide

section
variable {F : Type} [Field F] [CharZero F] {α β : F} (ha : α≠0) (hb : β≠0) (hab : α≠β)
theorem at_digits (u v x y : ℤˣ) :
    pairing ha hb hab 1 (geomTor ha hb hab u v) (geomTor ha hb hab x y) =
      ReciprocalSums.WeilPairing.Descent.encode F ((if u=1 then 0 else 1)*(if y=1 then 0 else 1)+
        (if v=1 then 0 else 1)*(if x=1 then 0 else 1)) := by
  have hp (a b : ℤˣ) : (2:ℕ) • geomTor ha hb hab a b=0 := by
    rw [two_nsmul,geomTor_double]
  have hz (a b : ℤˣ) : geomTor ha hb hab a b=0 ↔ a=1 ∧ b=1 :=
    torsion_eq_zero _ _ _
  have he : geomTor ha hb hab u v=geomTor ha hb hab x y ↔ u=x ∧ v=y :=
    ⟨torsion_injective (emb_zero ha) (emb_zero hb) ((ι F).injective.ne hab),
      fun e => congrArg₂ (geomTor ha hb hab) e.1 e.2⟩
  have hd := at_two ha hb hab (hp u v) (hp x y)
  simp only [ne_eq,hz,he] at hd
  have hh := hd.trans (binary_det u v x y).symm
  rw [ReciprocalSums.WeilPairing.Descent.encode]
  by_cases e : ((if u=1 then 0 else 1)*(if y=1 then 0 else 1)+
       (if v=1 then 0 else 1)*(if x=1 then 0 else 1) : ZMod 2) = 0
  ·   rw [if_pos e]
      have ht := root ha hb hab (a:=1) (P:=geomTor ha hb hab u v) (Q:=geomTor ha hb hab x y)
        (by rw [pow_one];exact hp u v) (by rw [pow_one];exact hp x y)
      rw [pow_one] at ht
      apply Units.ext
      have hv := congrArg Units.val ht
      rw [Units.val_pow_eq_pow_val,Units.val_one] at hv
      exact (sq_eq_one_iff.mp hv).resolve_right fun h => hh.mp (Units.ext h) e
  · rw [if_neg e]
    exact hh.mpr e
end

variable {α β : ℚ} (ha : α≠0) (hb : β≠0) (hab : α≠β)
theorem place_pair (v : Site) (a : Γ ℚ)
    (ht : placeMap v α≠0) (hu : placeMap v β≠0) (he : placeMap v α≠placeMap v β)
    (n : ℕ) (P Q : Geom α β) :
    Units.map (twistedMap v a).toMonoidHom (pairing ha hb hab n P Q) =
      pairing ht hu he n (place α β v a P) (place α β v a Q) := by
  change Units.map (closureMap (placeMap v)).toMonoidHom
    (Units.map (a⁻¹).toRingHom.toMonoidHom (pairing ha hb hab n P Q))=_
  rw [equivariant]
  exact embed ha hb hab ht hu he _ (over_base (placeMap v) α) (over_base (placeMap v) β) _ _ _

private theorem fixed_div {k : Type} [Field k] {A B : k} {P : Geom A B}
    {g : Γ k} {n : ℕ} (h : n • (act (stable A B) g P-P) = 0) :
    act (stable A B) g (n • P) = n • P := by
  change actHom (stable A B) g (n • P)=_
  rw [nsmul_sub] at h
  rw [map_nsmul]
  exact sub_eq_zero.mp h

theorem split_at (v : Site) (a : Γ ℚ) (n : ℕ)
    {F G : Γ ℚ → Geom α β} (hF : AtSite v a F) (hG : AtSite v a G)
    (h₁ : ∀ σ, (2:ℕ)^n • F σ = 0) (h₂ : ∀ σ, (2:ℕ)^n • G σ = 0) :
    Split ⊤ (2^n) (localValue v a
      (fun g h => pairing ha hb hab n (F g) (act (stable α β) g (G h)))) := by
  obtain ⟨P,hP⟩ := hF
  obtain ⟨Q,hQ⟩ := hG
  have ht := (map_ne_zero_iff _ (placeMap v).injective).mpr ha
  have hu := (map_ne_zero_iff _ (placeMap v).injective).mpr hb
  have he := (placeMap v).injective.ne hab
  obtain ⟨b,hb₀,hr,hc⟩ := relative_cup ht hu he n ⊤ P Q
    (fun g _ => fixed_div (by rw [hP g,←map_nsmul,h₁,map_zero]))
    (fun g _ => fixed_div (by rw [hQ g,←map_nsmul,h₂,map_zero]))
  refine ⟨b,hb₀,fun g hg => ⟨hr g hg,fun h hh => ?_⟩⟩
  change Units.map (twistedMap v a).toMonoidHom (pairing ha hb hab n
    (F (twistedRes v a g)) (act (stable α β) (twistedRes v a g) (G (twistedRes v a h)))) = _
  rw [place_pair ha hb hab v a ht hu he,place_act,←hP g,←hQ h]
  exact hc g hg h hh

end ReciprocalSums.CrossPrime.Triad
