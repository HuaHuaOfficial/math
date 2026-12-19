import ReciprocalSums.Descent.TateModules.TateFibre

/-! The order-2^k part of the actual level is precisely the dual of
the lowering chain, not arbitrary cyclic data of the same cardinality. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate
open scoped Classical
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
variable {A : Type} [CommRing A] {p N n k : ℕ} {f : Form p N}
variable (o : Oriented A f) (e : A →+* ℤ_[2]) {I : Ideal A} {u : ℤ_[2]}

theorem level_power (hd : 2∣N) (hi : Clean I 2) (hu : IsUnit u) (m k : ℕ) :
    level ((red k).comp e) (H o e I (m+k) u) =
      scale ((2:A)^k) (H o e I m u) := by
  obtain ⟨P,hl,hr⟩ := dyadic_pair o hd e k
  have hI : Clean I (2^k) := by
    unfold Clean;rw [Nat.cast_pow,← Ideal.span_singleton_pow];exact hi.pow_right
  have he (x : A) : (2:ℤ_[2])^(m+k) ∣ diff o e u (2^k*x) ↔
      (2:ℤ_[2])^m ∣ diff o e u x := by
    rw [show diff o e u (2^k*x) = 2^k*diff o e u x by
      simp only [diff,map_mul,map_pow,map_ofNat]; ring,
      add_comm,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))]
  ext x
  constructor
  · rintro ⟨⟨hx,hδ⟩,hb⟩
    change red k (e x) = 0 at hb
    have hr' : P.r x = 0 := by
      have ht := (red_zero k _).mpr (dvd_trans
        (pow_dvd_pow _ (show k ≤ m+k by omega)) hδ)
      rw [diff,map_sub,map_mul,hb,zero_sub,neg_eq_zero] at ht
      rw [hr,RingHom.comp_apply,RingHom.comp_apply]
      exact (hu.map (red k)).mul_left_cancel (ht.trans (mul_zero _).symm)
    obtain ⟨y,hy⟩ := P.pair_ker hI ⟨x,hx⟩ (by rw [hl];exact hb) hr'
    have hy' : 2^k*(y:A)=x := by
      simpa [nsmul_eq_mul] using congrArg Subtype.val hy
    exact ⟨y,⟨y.property,(he _).mp (by rw [hy'];exact hδ)⟩,hy'⟩
  rintro ⟨y,⟨hy,hδ⟩,rfl⟩
  change ((2:A)^k*y ∈ I ∧ _) ∧ red k (e (2^k*y))=0
  exact ⟨⟨I.mul_mem_left _ hy,(he _).mpr hδ⟩,
    (red_zero k _).mpr (by rw [map_mul,map_pow,map_ofNat];exact dvd_mul_right _ _)⟩

variable [IsDedekindDomain A] [Fintype (ClassGroup A)] {π : A →+* ZMod N}
theorem marked_part (S : DyadicAt p π) (hd : 2∣N)
    (hi : Clean I 2) (hu : IsUnit u) (m k : ℕ) (hk : 2^k ∣ N) :
    level ((ZMod.castHom hk (ZMod (2^k))).comp π) (H o S.e I (m+k) u) =
      scale ((2:A)^k) (H o S.e I m u) := by
  rw [← level_power o S.e hd hi hu,level,level,← S.level k hk,red,← S.place]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate
