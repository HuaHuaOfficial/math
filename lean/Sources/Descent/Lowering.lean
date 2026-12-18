import ReceiverSibling
import ReceiverQuotient

/-! Exact degree of the *actual* quotient H_{m+k} → H_m. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
variable {A : Type} [CommRing A] {p N : ℕ} {f : Form p N}
variable (o : Oriented A f) (e : A →+* ℤ_[2])
variable (I : Ideal A) (u : ℤ_[2])

abbrev Lat (m : ℕ) := (H o e I m u).map o.i.toAddMonoidHom

theorem inclusion (m k : ℕ) : Lat o e I u (m+k) ≤ Lat o e I u m := by
  apply AddSubgroup.map_mono
  intro x hx
  exact ⟨hx.1,dvd_trans (pow_dvd_pow _ (Nat.le_add_right m k)) hx.2⟩

abbrev lower (m k : ℕ) :
    (ℂ ⧸ Lat o e I u (m+k)) →+ (ℂ ⧸ Lat o e I u m) :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id ℂ) (inclusion o e I u m k)

theorem onto (m k : ℕ) : Function.Surjective (lower o e I u m k) := by
  intro x
  exact QuotientAddGroup.induction_on x fun z => ⟨QuotientAddGroup.mk z,rfl⟩

def line (Y : A) (m : ℕ) : ℤ →+ A where
  toFun a := a*((2:A)^m*Y)
  map_zero' := by simp
  map_add' := by intro a b;rw [Int.cast_add,add_mul]

theorem at_line {Y : A} (hY : Y∈I) (hy : IsUnit (diff o e u Y)) (m k : ℕ) (a : ℤ) :
    line Y m a ∈ H o e I (m+k) u ↔ (a:ZMod (2^k)) = 0 := by
  have hx : (a:A)*(2^m*Y) ∈ I := I.mul_mem_left _ (I.mul_mem_left _ hY)
  change ((a:A)*(2^m*Y) ∈ I ∧ (2:ℤ_[2])^(m+k) ∣ diff o e u (a*((2:A)^m*Y))) ↔ _
  rw [and_iff_right hx,show diff o e u (a*((2:A)^m*Y)) =
    (2:ℤ_[2])^m*(a*diff o e u Y) by
    simp only [diff,map_mul,map_pow,map_ofNat,map_intCast];ring,
    pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num)),unit_factor hy,
    ← red_zero,map_intCast]

variable [IsDedekindDomain A] [Ring.HasFiniteQuotients A] [Fact p.Prime]
theorem exact_degree (hd : 2∣N) (J : (Ideal A)⁰) (hi : Clean J.val 2)
    (hu : IsUnit u) (m k : ℕ) :
    Nonempty (ZMod (2^k) ≃+ (lower o e J.val u m k).ker) := by
  obtain ⟨c,Y,_,_,h⟩ := coordinates o J
  have hY := diff_Y o e hd hi h hu
  have hy : Y∈J.val := (h _).mpr ⟨0,1,by simp⟩
  obtain ⟨j,hj⟩ := choose_j o e hY c (m+k)
  let src := Lat o e J.val u (m+k)
  let g := (QuotientAddGroup.mk' src).comp (o.i.toAddMonoidHom.comp (line Y m))
  let r := (Int.castRingHom (ZMod (2^k))).toAddMonoidHom
  have hr : Function.Surjective r := ZMod.intCast_surjective
  have he : r.ker = g.ker := by
    ext x
    change (x:ZMod (2^k)) = 0 ↔ ((o.i (line Y m x):ℂ) : ℂ ⧸ src)=0
    rw [← at_line o e J.val u hy hY,QuotientAddGroup.eq_zero_iff]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h',h''⟩ => o.inj h'' ▸ h'⟩
  have hk : g.range = (lower o e J.val u m k).ker := by
    ext z
    induction z using QuotientAddGroup.induction_on with
    | _ z =>
      change (∃ x : ℤ, ((o.i (line Y m x):ℂ) : ℂ ⧸ src) = (z : ℂ ⧸ src)) ↔
        (z : ℂ ⧸ Lat o e J.val u m) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      constructor
      · rintro ⟨x,hx⟩
        have ht : line Y m x ∈ H o e J.val m u :=
          (at_line o e J.val u hy hY m 0 x).mpr (by rw [pow_zero];exact Subsingleton.elim _ _)
        have hv : o.i (line Y m x) ∈ Lat o e J.val u m := ⟨_,ht,rfl⟩
        exact sub_sub_cancel (o.i (line Y m x)) z ▸
          (Lat o e J.val u m).sub_mem hv
            (inclusion o e J.val u m k (QuotientAddGroup.eq_iff_sub_mem.mp hx))
      rintro ⟨t,ht,rfl⟩
      obtain ⟨a,b,rfl⟩ := (lattice_basis o e h hY
        (dvd_trans (pow_dvd_pow _ (Nat.le_add_right m k)) hj) t).mp ht
      refine ⟨b,QuotientAddGroup.eq_iff_sub_mem.mpr ?_⟩
      have ha := (lattice_basis o e h hY hj _).mpr ⟨-a,0,rfl⟩
      refine ⟨_,ha,?_⟩
      change o.i _ = o.i ((b:A)*(2^m*Y))-o.i _
      rw [← map_sub];congr 1;push_cast;ring
  rw [← hk]
  exact ⟨((QuotientAddGroup.quotientKerEquivOfSurjective r hr).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq he)).trans
    (QuotientAddGroup.quotientKerEquivRange g)⟩

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.onto
#print axioms DotsCurve.Center.Receiver.CM.Tate.exact_degree