import ReciprocalSums.Modularity.ParabolicC
import ReciprocalSums.DescentCohomology.CTFieldSum
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Recover a period law up to a single rational denominator from a true
Euler deletion. A fixed bottom-right entry gives a finite set of periods.
The contraction is on those exact readings, not on a norm of the function. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.Redeem
open UpperHalfPlane Filter ReciprocalSums.ModularForms ReciprocalSums.ModularForms.Projector ReciprocalSums.ModularForms.Cusp
  CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Classical MatrixGroups
variable {N q : ℕ} {F : ℍ → ℂ}

variable {G : AddSubgroup ℂ} {a e : ℤ}

/-- Actual two-step Euler numerator at q.  At a multiplicative prime
take e=0; at a good prime take e=1. -/
def erase (q : ℕ) [Fact q.Prime] (a e : ℤ) (F : ℍ → ℂ) (z : ℍ) : ℂ :=
  (q:ℂ)*F z - (a:ℂ)*F (node q none z) + (e:ℂ)*F (node q none (node q none z))

/-- A single right shear makes both dilations integral at the same level.
Indeed c(1-ad) = -bc². -/
lemma prepare (hf : F ∈ mild) (h : AdditiveLaw N F)
    (hqN : q^2 ∣ N) (γ : SL(2,ℤ)) (hγ : (N:ℤ) ∣ γ 1 0) :
    ∃ κ : SL(2,ℤ), ((N:ℤ)*q)*q ∣ κ 1 0 ∧ κ 1 1 = γ 1 1 ∧ period F κ = period F γ := by
  let v := -γ 0 0 * γ 1 0
  refine ⟨γ * lo v, ?_, (slide γ v).2, roll hf h γ hγ (dvd_mul_of_dvd_right hγ _)⟩
  rw [(slide γ v).1, show γ 1 0 + γ 1 1 * v = (-γ 0 1)*(γ 1 0 * γ 1 0) by
    unfold v
    linear_combination -(γ 1 0) * Cusp.det γ, mul_assoc, ← pow_two]
  have hh : (q:ℤ)^2 ∣ γ 1 0 := dvd_trans (by exact_mod_cast hqN : (q:ℤ)^2 ∣ (N:ℤ)) hγ
  exact dvd_mul_of_dvd_right (mul_dvd_mul hγ hh) _

lemma dilate (q : ℕ) [Fact q.Prime] (n : ℤ) (γ : SL(2,ℤ)) (hc : n*q ∣ γ 1 0) :
    ∃ κ : SL(2,ℤ), n ∣ κ 1 0 ∧ κ 1 1 = γ 1 1 ∧
      ∀ z : ℍ, node q none (γ • z) = κ • node q none z := by
  obtain ⟨u,hu⟩ := hc
  have hv : (n*u)*q = γ 1 0 := by rw [hu]; ring
  have ht : γ 0 0 * γ 1 1 - (q*γ 0 1)*(n*u) = 1 := by
    linear_combination Cusp.det γ - (γ 0 1) * hv
  let κ := Cusp.make _ _ _ _ ht
  refine ⟨κ, dvd_mul_right _ _, rfl, fun z => ?_⟩
  apply UpperHalfPlane.ext
  change (q:ℂ)*((γ • z:ℍ):ℂ) = ((κ • node q none z : ℍ):ℂ)
  unfold κ
  rw [mob, mob_make]
  change (q:ℂ) * (((γ 0 0:ℂ)*z + (γ 0 1:ℂ))/((γ 1 0:ℂ)*z + (γ 1 1:ℂ))) =
    ((γ 0 0:ℂ)*((q:ℂ)*z) + ((q*γ 0 1:ℤ):ℂ)) /
      (((n*u:ℤ):ℂ)*((q:ℂ)*z) + (γ 1 1:ℂ))
  rw [← hv, ← mul_div_assoc]
  push_cast
  congr 1 <;> ring

lemma actual [Fact q.Prime] (hf : F ∈ mild) (h : AdditiveLaw N F)
    (hqN : q^2 ∣ N) (hg : ReciprocalSums.ModularForms.Projector.law N G (erase q a e F))
    (γ : SL(2,ℤ)) (hγ : (N:ℤ) ∣ γ 1 0) :
    ∃ κ ι : SL(2,ℤ), ((N:ℤ) ∣ κ 1 0 ∧ κ 1 1 = γ 1 1) ∧
      ((N:ℤ) ∣ ι 1 0 ∧ ι 1 1 = γ 1 1) ∧
      q • period F γ - a • period F κ + e • period F ι ∈ G := by
  obtain ⟨σ,hs,hd,hp⟩ := prepare hf h hqN γ hγ
  obtain ⟨κ,hk,hkd,ek⟩ := dilate q ((N:ℤ)*q) σ hs
  obtain ⟨ι,hi,hid,ei⟩ := dilate q (N:ℤ) κ hk
  have hk' : (N:ℤ) ∣ κ 1 0 := dvd_trans (dvd_mul_right _ _) hk
  have hs' : (N:ℤ) ∣ σ 1 0 := dvd_trans (dvd_mul_right _ _)
    (dvd_trans (dvd_mul_right _ _) hs)
  refine ⟨κ, ι, ⟨hk', hkd.trans hd⟩, ⟨hi, hid.trans (hkd.trans hd)⟩, ?_⟩
  have hx := hg σ hs' Cusp.base
  simp only [erase, ek, ei] at hx
  rw [← hp, nsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul,
    ← evaluate h hs' Cusp.base, ← evaluate h hk' (node q none Cusp.base),
    ← evaluate h hi (node q none (node q none Cusp.base))]
  convert hx using 1
  ring

/-- No saturation hypothesis on G. -/
def hull (G : AddSubgroup ℂ) : Submodule ℚ ℂ where
  carrier := {x | ∃ n : ℕ, 0<n ∧ (n:ℂ)*x ∈ G}
  zero_mem' := ⟨1,one_pos,by simp⟩
  add_mem' := by
    rintro x y ⟨n,hn,hx⟩ ⟨m,hm,hy⟩
    refine ⟨n*m, mul_pos hn hm, ?_⟩
    have hz := G.add_mem (G.nsmul_mem hx m) (G.nsmul_mem hy n)
    rw [nsmul_eq_mul,nsmul_eq_mul] at hz
    rw [Nat.cast_mul, show (n:ℂ)*m*(x+y) = m*((n:ℂ)*x)+n*((m:ℂ)*y) by ring]
    exact hz
  smul_mem' := by
    rintro r x ⟨n,hn,hx⟩
    refine ⟨n*r.den, mul_pos hn r.den_pos, ?_⟩
    have hz := G.zsmul_mem hx r.num
    rw [zsmul_eq_mul] at hz
    have hd : (r.den:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
    rw [Nat.cast_mul, ← Rat.cast_smul_eq_qsmul ℂ, smul_eq_mul, Rat.cast_def]
    convert hz using 1
    field_simp

lemma consequence [Fact q.Prime] (hf : F ∈ mild) (h : AdditiveLaw N F)
    (hN : 0<N) (hqN : q^2 ∣ N) (hg : ReciprocalSums.ModularForms.Projector.law N G (erase q a e F))
    (ha : |a| + |e| < (q:ℤ)) (γ : SL(2,ℤ)) (hγ : (N:ℤ) ∣ γ 1 0) :
    period F γ ∈ hull G := by
  by_contra hx
  obtain ⟨l,hl,hlG⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have hl0 (y : ℂ) (hy : y∈G) : l y = 0 := by
    have hy' : y ∈ hull G := ⟨1, one_pos, by simpa using hy⟩
    have : l y ∈ (hull G).map l := ⟨y, hy', rfl⟩
    rwa [hlG,Submodule.mem_bot] at this
  have hd : γ 1 1 ≠ 0 := by
    intro hd0
    have hc : (q:ℤ) ∣ γ 1 0 := by
      refine dvd_trans ?_ hγ
      exact_mod_cast dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hqN
    have he : (q:ℤ) ∣ 1 := by
      have hh := Cusp.det γ
      rw [hd0,mul_zero,zero_sub] at hh
      exact dvd_trans (dvd_neg.mpr (dvd_mul_of_dvd_right hc _)) (dvd_of_eq hh)
    exact (Fact.out : q.Prime).ne_one (Nat.eq_one_of_dvd_one (by exact_mod_cast he))
  have ht := fixed_d hf h hN hd
  let f : ℂ → ℚ := fun y => |l y|
  have hmem : period F γ ∈ ht.toFinset :=
    ht.mem_toFinset.mpr ⟨⟨γ,hγ,rfl⟩,rfl⟩
  obtain ⟨w,hw,hm⟩ := Finset.exists_max_image ht.toFinset f ⟨_,hmem⟩
  have hp : 0 < |l w| := lt_of_lt_of_le (abs_pos.mpr hl) (hm _ hmem)
  obtain ⟨⟨σ,hs,hs'⟩,rfl⟩ := ht.mem_toFinset.mp hw
  obtain ⟨κ,ι,⟨hk,hk'⟩,⟨hi,hi'⟩,ht'⟩ := actual hf h hqN hg σ hs
  have hb := hl0 _ ht'
  rw [map_add,map_sub,map_nsmul,map_zsmul,map_zsmul,
      nsmul_eq_mul,zsmul_eq_mul,zsmul_eq_mul] at hb
  have hk0 : |l (period F κ)| ≤ |l (period F σ)| :=
    hm _ (ht.mem_toFinset.mpr ⟨⟨κ,hk,hk'.trans hs'⟩,rfl⟩)
  have hi0 : |l (period F ι)| ≤ |l (period F σ)| :=
    hm _ (ht.mem_toFinset.mpr ⟨⟨ι,hi,hi'.trans hs'⟩,rfl⟩)
  have ha' : |(a:ℚ)| + |(e:ℚ)| < (q:ℚ) := by exact_mod_cast ha
  apply (not_le_of_gt (mul_lt_mul_of_pos_right ha' hp))
  have he : (q:ℚ)*l (period F σ) =
      (a:ℚ)*l (period F κ) - (e:ℚ)*l (period F ι) := by linear_combination hb
  calc
    _ = |(q:ℚ)*l (period F σ)| := by rw [abs_mul,abs_of_nonneg (show (0:ℚ) ≤ (q:ℚ) from Nat.cast_nonneg q)] <;> rfl
    _ = |(a:ℚ)*l (period F κ) - (e:ℚ)*l (period F ι)| := congrArg abs he
    _ ≤ |(a:ℚ)*l (period F κ)| + |(e:ℚ)*l (period F ι)| := by
      simpa only [sub_zero,zero_sub,abs_neg] using
        (abs_sub_le ((a:ℚ)*l (period F κ)) 0 ((e:ℚ)*l (period F ι)))
    _ ≤ _ := by
      rw [abs_mul,abs_mul,add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hk0 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hi0 (abs_nonneg _))

def integral (F : ℍ → ℂ) (G : AddSubgroup ℂ) : Subgroup SL(2,ℤ) where
  carrier := {γ | ∀ z : ℍ, F (γ • z) - F z ∈ G}
  one_mem' := fun z => by simp
  mul_mem' := by
    intro g h hg hh z
    rw [mul_smul, ← sub_add_sub_cancel _ (F (h • z)) _]
    exact G.add_mem (hg (h • z)) (hh z)
  inv_mem' := by
    intro g hg z
    have hh := G.neg_mem (hg (g⁻¹ • z))
    rwa [smul_inv_smul,neg_sub] at hh

open ModularGroup in
theorem common (h : AdditiveLaw N F) (hN : 0<N)
    (hh : ∀ γ : SL(2,ℤ), (N:ℤ) ∣ γ 1 0 → period F γ ∈ hull G) :
    ∃ K : ℕ, 0<K ∧ ReciprocalSums.ModularForms.Projector.law N G (fun z => (K:ℂ)*F z) := by
  let : NeZero N := ⟨hN.ne'⟩
  let : Group.FG SL(2,ℤ) := Group.fg_iff.mpr
    ⟨{ModularGroup.S,ModularGroup.T}, SpecialLinearGroup.SL2Z_generators,
      (Set.finite_singleton ModularGroup.T).insert ModularGroup.S⟩
  have hg : (Gamma0 N).FG := (Group.fg_iff_subgroup_fg _).mp inferInstance
  obtain ⟨s, hs, hf⟩ := (Gamma0 N).fg_iff.mp hg
  have hm (γ : s) : (N:ℤ) ∣ γ.val 1 0 :=
    mem_level.mp (show γ.val ∈ Gamma0 N from hs ▸ Subgroup.subset_closure γ.property)
  let : Fintype s := hf.fintype
  choose k hk ht using (show ∀ γ : s, ∃ n : ℕ, 0<n ∧ (n:ℂ)*period F γ.val ∈ G
    from fun γ => hh γ.val (hm γ))
  let K := ∏ γ : s, k γ
  refine ⟨K,Finset.prod_pos (fun i _ => hk i),?_⟩
  have hle : Gamma0 N ≤ integral (fun z => (K:ℂ)*F z) G := by
    rw [← hs, Subgroup.closure_le]
    intro γ hγ z
    let i : s := ⟨γ,hγ⟩
    obtain ⟨d,hd⟩ : k i ∣ K := Finset.dvd_prod_of_mem k (Finset.mem_univ i)
    have hm' : (N:ℤ) ∣ γ 1 0 := hm i
    change (K:ℂ)*F (γ • z) - (K:ℂ)*F z ∈ G
    rw [← mul_sub, evaluate h hm' z, hd, Nat.cast_mul, mul_comm (k i:ℂ), mul_assoc]
    simpa only [nsmul_eq_mul] using G.nsmul_mem (ht i) d
  exact fun γ hγ => hle (mem_level.mpr hγ)

/-- The same original function, same level, same lattice; a single
nonzero natural scaling works simultaneously on the whole group. -/
theorem redeem [Fact q.Prime] (hf : F ∈ mild) (h : AdditiveLaw N F)
    (hN : 0<N) (hqN : q^2 ∣ N) (hg : ReciprocalSums.ModularForms.Projector.law N G (erase q a e F))
    (ha : |a| + |e| < (q:ℤ)) :
    ∃ K : ℕ, 0<K ∧ ReciprocalSums.ModularForms.Projector.law N G (fun z => (K:ℂ)*F z) :=
  common h hN (consequence hf h hN hqN hg ha)


open ReciprocalSums.EllipticCurves.TateImage CM.QSeries ReciprocalSums.WeilPairing.FixedOdd ZMod

/-- Each of the three rational 2-torsion abscissas deletes one possible
unit of character sum.  No Hasse theorem is needed. -/
theorem strict_good (m : ℚ) [hq : Fact q.Prime] (hp : ¬q∣bad m) :
    |pointTrace m q| + |(1:ℤ)| < (q:ℤ) := by
  have ho : q ≠ 2 := by intro eq; apply hp; rw [eq]; exact bad_even m
  have hd := smooth_reduction hp
  have h0 : muBar m q ≠ 0 := by
    intro hz
    exact hd (by simp [ReciprocalSums.EllipticCurves.discriminant, hz])
  have h1 : muBar m q ≠ 1 := by
    intro hz
    exact hd (by simp [ReciprocalSums.EllipticCurves.discriminant, hz])
  let s : Finset (ZMod q) := {0,1,muBar m q}
  let f : ZMod q → ℤ := fun x => quadraticChar (ZMod q) (x*(x-1)*(x-muBar m q))
  have hs : s.card = 3 := by simp [s, h0.symm, h1.symm]
  have hv : ∑ x ∈ s, f x = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [f]
  have he : |pointTrace m q| ≤ (sᶜ.card:ℤ) := by
    rw [← naked_good ho m hd, naked, abs_neg]
    change |∑ x, f x| ≤ _
    rw [← Finset.sum_add_sum_compl s f, hv, zero_add]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hu : (sᶜ.card:ℤ) = ∑ _x ∈ sᶜ, (1:ℤ) := by simp
    rw [hu]
    apply Finset.sum_le_sum
    intro x _
    by_cases hh : x*(x-1)*(x-muBar m q)=0
    · simp [f,hh]
    rcases quadraticChar_dichotomy hh with h|h <;> rw [show f x = _ from h] <;> simp
  have hq' : sᶜ.card + 3 = q := by
    rw [← hs, Finset.card_compl_add_card, ZMod.card]
  rw [abs_one]
  omega

theorem strict_bad (m : ℚ) [hq : Fact q.Prime] :
    |residue m q| ≤ 1 := by
  rw [residue_true,badTrace]
  split
  · rcases Int.units_eq_one_or (Node.localSign (-scaleAt m q)) with h|h <;> simp [h]
  · simp

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.Redeem
