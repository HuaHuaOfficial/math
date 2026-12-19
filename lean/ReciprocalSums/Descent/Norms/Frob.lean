import ReciprocalSums.Descent.ComplexMultiplication.CMChart

/-! At a split two, the actual same-place reciprocal j's on two
successive lattices are related by Frobenius modulo sixteen.  The
auxiliary ideal is required to be coprime to two only. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.ComplexMultiplication.Analytic Velu Tate IsUltrametricDist
open scoped Classical nonZeroDivisors
local notation "K₂" => ℂ_[2]

theorem near_square {x : K₂} (hx : ‖x / 4096‖=1) :
    ‖((x+256)^3/x^2)⁻¹ - (((x+16)^3/x)⁻¹)^2‖ ≤ 1/16 := by
  let u := x/4096
  let z := 1+16*u
  have hx0 : x≠0 := by intro h; rw [h,zero_div,norm_zero] at hx; exact zero_ne_one hx
  have hu : ‖u‖=1 := hx
  have ht : ‖(16:K₂)*u‖=1/16 := by
    rw [show (16:K₂)=2^4 by norm_num,norm_mul,norm_pow,two_norm,hu]; norm_num
  have hz : ‖z‖=1 := one_plus (ht.trans_lt (by norm_num))
  have hz3 : ‖z^2+z+1‖ ≤ 1 :=
    add_norm_le (add_norm_le (by rw [norm_pow,hz,one_pow]) hz.le) (by rw [norm_one])
  have hn : z≠0 := by intro h;rw [h,norm_zero] at hz;exact zero_ne_one hz
  have h1 : ‖1-z^3‖ ≤ 1/16 := by
    rw [show 1-z^3=-(16*u)*(z^2+z+1) by unfold z;ring,norm_mul,norm_neg,ht]
    exact mul_le_of_le_one_right (by norm_num) hz3
  obtain ⟨ht₀,ht₁⟩ := unit_formula hx
  have ht₂ : ‖((x+256)^3/x^2)⁻¹ - u^2‖ ≤ 1/16 := by
    have h : (x+256)^3/x^2=z^3/u^2 := by unfold z u;field_simp;ring
    rw [h,inv_div,show u^2/z^3-u^2=u^2*(1-z^3)/z^3 by field_simp,
      norm_div,norm_mul,norm_pow,hu,norm_pow,hz,one_pow,one_pow,div_one,one_mul]
    exact h1
  let w := ((x+16)^3/x)⁻¹
  have hu' : ‖u^2-w^2‖ ≤ 1/16 := by
    have hw : ‖w‖=1 := by unfold w;rw [norm_inv,ht₀,inv_one]
    have hw' : ‖u-w‖≤1/256 := by rw [norm_sub_rev];exact ht₁
    rw [sq_sub_sq,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (add_norm_le hu.le hw.le)).trans
      (hw'.trans (by norm_num))
  rw [←sub_add_sub_cancel _ (u^2)]
  exact (norm_add_le_max _ _).trans (max_le ht₂ hu')

variable {A : Type} [CommRing A] {p N : ℕ} {f : Form p N} (o : Oriented A f)
    {π : A →+* ZMod N}
def lower_form (hd : 2∣N) (f : Form p N) : Form p 2 :=
  ⟨f.b,N/2*f.c,by decide,by rw [f.discr,mul_assoc 4,mul_assoc 4,←mul_assoc 2, Nat.mul_div_cancel' hd],
   f.primitive.of_dvd_right hd⟩

def lower_orientation (hd : 2∣N) : Oriented A (lower_form hd f) := by
  refine ⟨o.root,o.discr,o.coords,o.i,o.inj,o.at_root,?_⟩
  intro B inst z hz
  apply o.eval
  have he : (N:B)*f.c=(↑(2:ℕ):B)*((N/2*f.c:ℕ):B) := by
    rw [←Nat.cast_mul,←Nat.cast_mul,←mul_assoc 2,Nat.mul_div_cancel' hd]
  rw [he]
  exact hz

variable [NeZero N] [IsDedekindDomain A] [Fintype (ClassGroup A)]
   (S : DyadicAt p π) [Fact p.Prime] [Ring.HasFiniteQuotients A]
   [CharZero A] [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

def lower_at (hd : 2∣N) : DyadicAt p (Head.part π hd) := by
  refine ⟨S.r,S.ω,S.root,S.half,S.e,S.faithful,S.even,?_,S.place,S.α,S.y,
    S.principal,S.dual,S.norm,S.L,S.log,S.unit⟩
  intro k hk
  rw [S.level k (dvd_trans hk hd)]
  have eq : ZMod.castHom (dvd_trans hk hd) (ZMod (2^k)) =
      (ZMod.castHom hk _).comp (ZMod.castHom hd (ZMod 2)) := Subsingleton.elim _ _
  rw [eq];rfl

theorem lower_H (hd : 2∣N) (I : Ideal A) (u : ℤ_[2]ˣ) (k : ℕ) :
    H (lower_orientation o hd) (lower_at S hd).e I k u=H o S.e I k u := by
  let O := lower_orientation o hd
  have tw : O.twin=o.twin := o.ext _ _ (by
    have h : O.twin o.root = -(f.b:A) - o.root := O.twin_root
    rw [h,o.twin_root])
  apply AddSubgroup.ext
  intro z
  change (z∈I ∧ (2:ℤ_[2])^k ∣ S.e z - (u:ℤ_[2])*S.e (O.twin z)) ↔
    (z∈I ∧ (2:ℤ_[2])^k ∣ S.e z - (u:ℤ_[2])*S.e (o.twin z))
  rw [tw]

variable {σ : ℂ →+* K₂} (hσ : ∀ z, σ (o.i z) = incl (S.e z))
include hσ

theorem chain_pair (hm : p%8=7) (hd : 2∣N) (J : (Ideal A)⁰) (hi : Clean J.val N)
    (u : ℤ_[2]ˣ) (k : ℕ) :
    ∃ x : K₂, ‖x / 4096‖=1 ∧
      σ (cusp (Lat o S.e J.val u (k+1)))=((x+256)^3/x^2)⁻¹ ∧
      σ (cusp (Lat o S.e J.val u (k+2)))=((x+16)^3/x)⁻¹ := by
  let ι := ReciprocalSums.ComplexMultiplication.Analytic.embedding
  obtain ⟨T,ht⟩ := table_exists o π _ (ready o S hm hd J hi u (k+2)) ι
  obtain ⟨Y,hy⟩ := table_exists o π _ (ready o S hm hd J hi u (k+1)) ι
  have hc := hi.smaller hd
  have hq : cusp (Lat o S.e J.val u (k+2))=ι ((jm T)⁻¹) := by
    have h := ji_quotient T (by rw [ht.right];exact Tate.ne o S.e hd J hc u.isUnit (k+2))
    change cusp T.tgt.lattice.toAddSubgroup = _ at h
    rw [ht.right] at h
    exact h
  have hr : cusp (Lat o S.e J.val u (k+1))=ι ((jm Y)⁻¹) := by
    have h := ji_quotient Y (by rw [hy.right];exact Tate.ne o S.e hd J hc u.isUnit (k+1))
    change cusp Y.tgt.lattice.toAddSubgroup = _ at h
    rw [hy.right] at h
    exact h
  obtain ⟨he,hj⟩ := step_j T o S hd J hc u (k+1) ht
  have hw := previous_j T o S hd J hc u k Y ht hy
  refine ⟨σ (ι (factor T)),?_,?_,?_⟩
  · rw [he];exact vertical_unit S o hσ hd hm J hc u.isUnit (k+1)
  · simp only [hr,hw,map_inv₀,map_div₀,map_pow,map_add,map_ofNat]
  · simp only [hq,hj,map_inv₀,map_div₀,map_pow,map_add,map_ofNat]

theorem down_pair (hm : p%8=7) (hd : 2∣N) (I : Ideal A) (hi : Clean I 2)
    (u : ℤ_[2]ˣ) (k : ℕ) :
    ∃ x : K₂, ‖x / 4096‖=1 ∧
      σ (cusp (Lat o S.e I u (k+1)))=((x+256)^3/x^2)⁻¹ ∧
      σ (cusp (Lat o S.e I u (k+2)))=((x+16)^3/x)⁻¹ := by
  obtain ⟨x,hx,he⟩ := hi.residue (Head.part π hd)
  let J : (Ideal A)⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero (by
    intro he'
    rw [he'] at hx
    have hz : x=0 := hx
    rw [hz,map_zero] at he
    exact zero_ne_one he)⟩
  have H' := chain_pair (lower_orientation o hd) (lower_at S hd)
    (σ:=σ) hσ hm dvd_rfl J hi u k
  obtain ⟨x,hx,he₁,he₂⟩ := H'
  have ht (l:ℕ) : Lat (lower_orientation o hd) (lower_at S hd).e J.val u l =
      Lat o S.e I u l := by
    unfold Tate.Lat
    rw [lower_H o S hd J.val u l]
    rfl
  rw [ht] at he₁ he₂
  exact ⟨x,hx,he₁,he₂⟩

theorem down_step (hm : p%8=7) (hd : 2∣N) (I : Ideal A) (hi : Clean I 2)
    (u : ℤ_[2]ˣ) (k : ℕ) :
    ‖σ (cusp (Lat o S.e I u (k+1))) -
      (σ (cusp (Lat o S.e I u (k+2))))^2‖ ≤ 1/16 := by
  obtain ⟨x,hx,he₁,he₂⟩ := down_pair o S hσ hm hd I hi u k
  rw [he₁,he₂]
  exact near_square hx

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return
