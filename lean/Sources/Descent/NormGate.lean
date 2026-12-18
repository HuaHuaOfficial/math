import ReceiverNormFlag
import ReceiverCMJet
import ReceiverTateValuation

/-! Spreading a true primitive denominator uniformly over a moving CM
family.  The filters can also vary the ideal and all the labels.  One
generic scalar coordinate suffices; no denominator hypothesis at a CM
point other than this one-dimensional escape is inserted here. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace DotsCurve.Center.Receiver.CM.QSeries.Quay
open Polynomial Filter IsUltrametricDist Tate Cascade
open scoped Classical Topology
local notation "K₂" => ℂ_[2]
local notation "k" => ZMod 2
variable {N n h:ℕ} {A:Type}

structure Scene (N:ℕ) (A:Type) where
  l : Filter A
  atZ : A → room N →+* K₂
  bounded : ∀ a, ∀ᶠ t in l, ‖atZ t a‖≤1

namespace Scene
variable (W:Scene N A)
def rising : Submonoid (room N) where
  carrier := {x | Tendsto (fun t => ‖W.atZ t x‖) W.l (𝓝 1)}
  one_mem' := by
    change Tendsto (fun t => ‖W.atZ t 1‖) W.l (𝓝 1)
    simp only [map_one,norm_one]
    exact tendsto_const_nhds
  mul_mem' {x y} hx hy := by
    change Tendsto (fun t => ‖W.atZ t x‖) W.l (𝓝 1) at hx
    change Tendsto (fun t => ‖W.atZ t y‖) W.l (𝓝 1) at hy
    change Tendsto (fun t => ‖W.atZ t (x*y)‖) W.l (𝓝 1)
    simpa only [map_mul,norm_mul,one_mul] using hx.mul hy

def fade : Ideal (room N) where
  carrier := {x | ∀ᶠ t in W.l, ‖W.atZ t x‖≤1/2}
  zero_mem' := by
    change ∀ᶠ t in W.l, ‖W.atZ t 0‖≤1/2
    exact Eventually.of_forall (fun _ => by rw [map_zero,norm_zero];norm_num)
  add_mem' {x y} hx hy := by
    change ∀ᶠ t in W.l, ‖W.atZ t x‖≤1/2 at hx
    change ∀ᶠ t in W.l, ‖W.atZ t y‖≤1/2 at hy
    change ∀ᶠ t in W.l, ‖W.atZ t (x+y)‖≤1/2
    filter_upwards [hx,hy] with t h₁ h₂
    rw [map_add]
    exact (norm_add_le_max _ _).trans (max_le h₁ h₂)
  smul_mem' x y hy := by
    change ∀ᶠ t in W.l, ‖W.atZ t (x*y)‖≤1/2
    change ∀ᶠ t in W.l, ‖W.atZ t y‖≤1/2 at hy
    filter_upwards [W.bounded x,hy] with t h₁ h₂
    rw [map_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans h₂

abbrev cutRing := ↥(room N) ⧸ W.fade
def cut : room N→+*W.cutRing := Ideal.Quotient.mk W.fade
def denomSet := W.rising.map W.cut
theorem cut_zero (x:room N) : W.cut x=0 ↔ ∀ᶠ t in W.l, ‖W.atZ t x‖≤1/2 :=
  Ideal.Quotient.eq_zero_iff_mem

structure Sound (n:ℕ) : Prop where
  horiz : ∀ p : ℤ[X], p.map (Int.castRingHom k)≠0 →
    Tendsto (fun t => ‖p.eval₂ (Int.castRingHom K₂) (W.atZ t (live N n))‖) W.l (𝓝 1)
  vert : ∀ d, d*2∣N → ∀ᶠ t in W.l,
    ‖W.atZ t (live N (d*2))-(W.atZ t (live N d))^2‖≤1/2


section generic
variable (D:Type) [CommRing D] [Algebra W.cutRing D] [IsLocalization W.denomSet D]
def into : room N→+*D := (algebraMap W.cutRing D).comp W.cut
include W D

theorem two : (2:D)=0 := by
  have hh : W.cut 2=0 := (W.cut_zero _).mpr <|
    Eventually.of_forall fun t => by rw [map_ofNat,two_norm]
  rw [←map_ofNat (W.into D) 2,into,RingHom.comp_apply,hh,map_zero]

def lift : k→+*D := by
  let f := Int.castRingHom k
  let g := Int.castRingHom D
  have hker : RingHom.ker f ≤ RingHom.ker g := by
    intro a ha
    have h : (a:k)=0 := RingHom.mem_ker.mp ha
    obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp h
    refine RingHom.mem_ker.mpr ?_
    change (a:D)=0
    rw [hb,Int.cast_mul,Int.cast_natCast,Nat.cast_ofNat,W.two D,zero_mul]
  exact f.liftOfSurjective ZMod.intCast_surjective ⟨g,hker⟩

theorem up (x:room N) (hx:x∈W.rising) : IsUnit (W.into D x) :=
  IsLocalization.map_units D (⟨W.cut x,x,hx,rfl⟩ : W.denomSet)

theorem back (x:room N) (hx:IsUnit (W.into D x)) :
    Tendsto (fun t => ‖W.atZ t x‖) W.l (𝓝 1) := by
  obtain ⟨_,⟨y,hy,rfl⟩,v,hv⟩ :=
    (IsLocalization.algebraMap_isUnit_iff (S:=D) (M:=W.denomSet)).mp hx
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective v
  have hh : W.cut (y-x*z)=0 := by
    rw [map_sub,map_mul,sub_eq_zero]
    exact hv.trans (congrArg (fun a => W.cut x*a) hz.symm)
  change Tendsto (fun t => ‖W.atZ t y‖) W.l (𝓝 1) at hy
  refine tendsto_order.mpr ⟨?_,fun c hc => (W.bounded _).mono fun _ h => h.trans_lt hc⟩
  intro c hc
  have hg := (tendsto_order.mp hy).1 (max c (1/2)) (max_lt hc (by norm_num))
  filter_upwards [(W.cut_zero _).mp hh,hg,W.bounded z] with t h₁ h₂ h₃
  rw [map_sub,map_mul] at h₁
  have hu := norm_add_le_max (W.atZ t y-W.atZ t x*W.atZ t z) (W.atZ t x*W.atZ t z)
  rw [sub_add_cancel] at hu
  have hhx := (le_max_iff.mp hu).resolve_left (not_le.mpr
    (h₁.trans_lt (lt_of_le_of_lt (le_max_right _ _) h₂)))
  rw [norm_mul] at hhx
  exact lt_of_le_of_lt (le_max_left _ _) h₂ |>.trans_le
    (hhx.trans (mul_le_of_le_one_right (norm_nonneg _) h₃))

theorem frob (d:ℕ) (hd : ∀ᶠ t in W.l,
    ‖W.atZ t (live N (d*2))-(W.atZ t (live N d))^2‖≤1/2) :
    W.into D (live N (d*2))=(W.into D (live N d))^2 := by
  apply sub_eq_zero.mp
  rw [←map_pow,←map_sub,into,RingHom.comp_apply]
  have hh : W.cut (live N (d*2)-(live N d)^2)=0 :=
    (W.cut_zero _).mpr (by simpa only [map_sub,map_pow] using hd)
  rw [hh,map_zero]

variable {W}

theorem Sound.valid (s:W.Sound n) (p:k[X]) (hp:p≠0) :
    IsUnit (at₀ (W.lift D) (W.into D (live N n)) p) := by
  obtain ⟨q,rfl⟩ := proxy_onto p
  rw [←RingHom.comp_apply,proxying,RingHom.comp_apply]
  apply W.up D
  let X₀ := live N n
  have he (t:A) : (W.atZ t).comp (eval₂RingHom (Int.castRingHom _) X₀) =
      eval₂RingHom (Int.castRingHom _) (W.atZ t X₀) := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    rw [RingHom.comp_apply,coe_eval₂RingHom,eval₂_X,coe_eval₂RingHom,eval₂_X]
  change Tendsto (fun t => ‖((W.atZ t).comp
    (eval₂RingHom (Int.castRingHom _) X₀)) q‖) W.l (𝓝 1)
  simp only [he,coe_eval₂RingHom]
  exact s.horiz q hp

theorem Sound.escape (s:W.Sound n) (hN:N=n*2^h) (hn:Odd n)
    {x:room N} (hx:light N x≠0) : Tendsto (fun t => ‖W.atZ t x‖) W.l (𝓝 1) :=
  W.back D _ ((transport hN hn (W.into D) (W.lift D) (s.valid D) (fun d hd => W.frob D d (s.vert d hd)) x).2 hx)

end generic
variable {W}
theorem Sound.large (s:W.Sound n) (hN:N=n*2^h) (hn:Odd n)
    {x:room N} (hx:light N x≠0) : Tendsto (fun t => ‖W.atZ t x‖) W.l (𝓝 1) :=
  s.escape (Localization W.denomSet) hN hn hx

theorem Sound.pass (s:W.Sound n) (hN:N=n*2^h) (hn:Odd n)
    {x y a:room N} (sing : light N y≠0) (hg:light N x=light N (y*a))
    (g:A→K₂) (he:∀ᶠ t in W.l, W.atZ t x=W.atZ t y*g t) :
    ∀ᶠ t in W.l, ‖g t-W.atZ t a‖ ≤ 2/3 := by
  obtain ⟨u,b,hu,hb⟩ := saturate hN hn (show light N (x-y*a)=0 by rw [map_sub,hg,sub_self])
  have up := (tendsto_order.mp (s.large hN hn (show light N (u*y)≠0 from by
    rw [map_mul];exact mul_ne_zero hu sing))).1 (3/4) (by norm_num)
  filter_upwards [he,up,W.bounded b] with t h₁ h₂ h₃
  have hx := congrArg (W.atZ t) hb
  rw [map_mul,map_sub,map_mul,h₁,←mul_sub,←mul_assoc,←map_mul,map_mul _ 2,map_ofNat] at hx
  have hz := congrArg norm hx
  rw [norm_mul,norm_mul,two_norm] at hz
  nlinarith [mul_le_mul_of_nonneg_right h₂.le (norm_nonneg (g t-W.atZ t a))]

#print axioms back
#print axioms Sound.large
#print axioms Sound.pass
end Scene
end DotsCurve.Center.Receiver.CM.QSeries.Quay

end

/-! Primitive descent for a rational modular reading. The denominator
need not start primitive: divide its *formal* dyadic content only after
multiplying both entries by exactly the same primitive modular form.
This preserves every actual ratio identity, even at a zero of that
multiplier. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace DotsCurve.Center.Receiver.CM.QSeries.Quay
open Polynomial
open scoped Classical
local notation "K₂" => ℂ_[2]
local notation "I" => PowerSeries ℤ
local notation "I₂" => PowerSeries ℤ_[2]
local notation "k" => ZMod 2
variable {N n h : ℕ}

def dark (N:ℕ) : room N→+*I₂ := (PowerSeries.map (algebraMap ℤ ℤ_[2])).comp (room N).subtype

theorem reduce_dark (x:room N) : PowerSeries.map PadicInt.toZMod (dark N x) = light N x := by
  rw [dark,RingHom.comp_apply,←RingHom.comp_apply,←PowerSeries.map_comp]
  rw [show PadicInt.toZMod.comp (algebraMap ℤ ℤ_[2]) = algebraMap ℤ k from Subsingleton.elim _ _]
  rfl

theorem two_factor {x:I} (hx:ink x=0) : (2:I)∣x := by
  have each (j:ℕ) : ∃a:ℤ, x.coeff j=2*a := by
    have hh := congrArg (PowerSeries.coeff j) hx
    rw [ink,PowerSeries.coeff_map,map_zero] at hh
    obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x.coeff j) 2).mp hh
    exact ⟨b, by simpa using hb⟩
  choose a ha using each
  refine ⟨PowerSeries.mk a,?_⟩
  ext j
  rw [PowerSeries.coeff_ofNat_mul,PowerSeries.coeff_mk,ha]

theorem content {x:I} (hx:x≠0) :
    ∃ r:ℕ, ∃ y:I, ink y≠0 ∧ x=2^r*y := by
  obtain ⟨j,hj⟩ : ∃ j:ℕ, x.coeff j ≠ 0 := by
    by_contra! he
    exact hx (PowerSeries.ext fun n => (he n).trans (map_zero _).symm)
  have aux : ∀ r:ℕ, ∀ z:I, z.coeff j ≠ 0 → (z.coeff j).natAbs≤r →
      ∃ s:ℕ, ∃ y:I, ink y≠0 ∧ z=2^s*y := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro z h₁ h₂
      by_cases u:ink z=0
      · obtain ⟨b,rfl⟩ := two_factor u
        rw [PowerSeries.coeff_ofNat_mul] at h₁ h₂
        rw [Int.natAbs_mul,show (2:ℤ).natAbs=2 from rfl] at h₂
        have hb := right_ne_zero_of_mul h₁
        have hn := Int.natAbs_pos.mpr hb
        obtain ⟨s,y,hy,h⟩ := ih (b.coeff j).natAbs (by omega) b hb le_rfl
        exact ⟨s+1,y,hy,by rw [h,pow_succ',mul_assoc]⟩
      exact ⟨0,z,u,by rw [pow_zero,one_mul]⟩
  exact aux _ x hj le_rfl

theorem coeff_two (R:Type) [CommRing R] [CharZero R] : (2:PowerSeries R)≠0 := by
  intro h
  have ht := congrArg (PowerSeries.constantCoeff (R:=R)) h
  rw [map_ofNat,map_zero] at ht
  exact two_ne_zero ht

theorem remove (hN:N=n*2^h) (hn:Odd n) {W:I₂}
    (x y:room N) (hy:y≠0) (he:dark N x=dark N y*W) :
    ∃ a b:room N, light N b≠0 ∧ light N a=light N b*PowerSeries.map PadicInt.toZMod W ∧
      ∀ (f:room N→+*K₂) (v:K₂), f x=f y*v → f a=f b*v := by
  obtain ⟨r,z,hz,hyz⟩ := content (show (room N).subtype y ≠ 0 from fun ht => hy (Subtype.ext ht))
  clear hy
  induction r generalizing x y z with
  | zero =>
    rw [pow_zero,one_mul] at hyz
    refine ⟨x,y,?_,?_,fun _ _ h => h⟩
    · rw [light,RingHom.comp_apply,hyz]
      exact hz
    rw [←reduce_dark x,←reduce_dark y,he,map_mul]
  | succ r ih =>
    have hy : light N y=0 := by
      rw [light,RingHom.comp_apply,hyz,pow_succ',map_mul,map_mul,map_ofNat]
      rw [show (2:PowerSeries k)=0 from by rw [←map_ofNat (PowerSeries.C (R:=k)) 2, show (2:k)=0 by decide, map_zero],
        zero_mul,zero_mul]
    have hx : light N x=0 := by rw [←reduce_dark,he,map_mul,reduce_dark,hy,zero_mul]
    obtain ⟨u,b,hu,hb⟩ := saturate hN hn hy
    obtain ⟨v,a,hv,ha⟩ := saturate hN hn hx
    have hz' : ink ((room N).subtype (u*v)*z)≠0 := by
      rw [map_mul,map_mul,map_mul]
      exact mul_ne_zero (mul_ne_zero hu hv) hz
    have h₁ : (room N).subtype (v*b)=2^r*((room N).subtype (u*v)*z) := by
      have h := congrArg (room N).subtype hb
      rw [map_mul,hyz,pow_succ',map_mul,map_ofNat] at h
      rw [map_mul,map_mul]
      apply mul_left_cancel₀ (coeff_two ℤ)
      linear_combination -((room N).subtype v)*h
    have generic {R:Type} [CommRing R] [IsDomain R] (hne:(2:R)≠0)
        (f:room N→+*R) (w:R) (h:f x=f y*w) : f (u*a)=f (v*b)*w := by
      have h₁ := congrArg f ha
      have h₂ := congrArg f hb
      rw [map_mul,map_mul,map_ofNat,h] at h₁
      rw [map_mul,map_mul,map_ofNat] at h₂
      rw [map_mul,map_mul]
      apply mul_left_cancel₀ hne
      linear_combination -(f u)*h₁+(f v)*w*h₂
    obtain ⟨c,d,hd,hc,ht⟩ := ih (x:=u*a) (y:=v*b) (z:=(room N).subtype (u*v)*z) (generic (coeff_two ℤ_[2]) (dark N) W he) hz' h₁
    exact ⟨c,d,hd,hc,fun f w hw => ht f w (generic two_ne_zero f w hw)⟩

#print axioms reduce_dark
#print axioms content
#print axioms remove
end DotsCurve.Center.Receiver.CM.QSeries.Quay

end

/-! One normalized dyadic integral cusp germ, all honest evaluations
on a moving disk. The support suffices already at a square level, as
the horizontal shifts contribute exactly two copies of each letter. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace DotsCurve.Center.Receiver.CM.QSeries.Quay
open Filter Jet
open scoped Classical
local notation "K₂" => ℂ_[2]
variable {N n h d:ℕ}

def rowJ (N:ℕ) : List ℕ → ℕ → room N
  | [], d => live N d
  | r::rs,d => rowJ N rs d + rowJ N rs (d*r^2)

theorem push_row (hN:N≠0) (rs:List ℕ) (hd:d≠0) (hc:d*rs.prod^2 ∣ N) :
    light N (rowJ N rs d) =
      PowerSeries.expand d hd (Jet.cusp (tree rs)) := by
  induction rs generalizing d with
  | nil =>
    simp only [List.prod_nil,one_pow,mul_one] at hc
    rw [rowJ,light_eq hN hc,tree,Jet.cusp,MvPolynomial.eval₂Hom_X',List.prod_nil,
      col,dite_eq_left hd,col,dite_eq_left one_ne_zero,PowerSeries.expand_one_apply]
  | cons r rs ih =>
    rw [List.prod_cons,mul_pow,←mul_assoc] at hc
    have hu := dvd_trans (dvd_mul_right _ _) hc
    have hv := ne_zero_of_dvd_ne_zero hN hu
    have hr := (pow_ne_zero_iff (by decide : 2≠0)).mp (right_ne_zero_of_mul hv)
    have hu' : d*rs.prod^2 ∣ N := by
      apply dvd_trans _ hc
      exact mul_dvd_mul_right (dvd_mul_right _ _) _
    rw [rowJ,map_add,ih hd hu',ih hv hc,tree,map_add,cusp_move hr,map_add,
      PowerSeries.expand_mul]

theorem wide (M:ℕ) : (tame (M^2)).toList.prod^2 ∣ M^2 := by
  rw [Finset.prod_toList]
  apply pow_dvd_pow_of_dvd
  have h : tame (M^2) ⊆ M.primeFactors := by
    intro r hr
    rw [←Nat.primeFactors_pow M (by decide : 2≠0)]
    exact (Finset.mem_erase.mp hr).2
  exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id h) (Nat.prod_primeFactors_dvd M)

def depleted (N:ℕ) := rowJ N (tame N).toList 1

theorem cusp_depleted (hN:N≠0) (hc:(tame N).toList.prod^2∣N) :
    light N (depleted N) = deprived N := by
  rw [depleted,push_row hN _ one_ne_zero (by rwa [one_mul]),
    PowerSeries.expand_one_apply,Jet.full]

variable {A : Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {e:ℕ} (τ:ℕ → Disk A e ≃ Disk A e) (F:Disk A e → K₂)

omit [Fintype (ClassGroup A)] in
theorem match_row (f:room N→+*K₂) (rs:List ℕ) (x:Disk A e)
    (he:∀ w:Word,(∀ r∈w,r∈rs)→w.prod∣rs.prod^2→f (live N (d*w.prod))=walk τ F x w) :
    f (rowJ N rs d) = onDisk τ F x (tree rs) := by
  induction rs generalizing d x with
  | nil =>
    have h := he [] (by simp) (by simp)
    simpa only [rowJ,tree,onDisk,MvPolynomial.eval₂Hom_X',walk,List.prod_nil,mul_one] using h
  | cons r rs ih =>
    rw [rowJ,tree,map_add,map_add,disk_move]
    congr 1
    · refine ih x ?_
      intro w hw hd
      apply he w (fun p h => List.mem_cons_of_mem _ (hw p h))
      rw [List.prod_cons,mul_pow]
      exact dvd_mul_of_dvd_right hd _
    refine ih _ ?_
    intro w hw hd
    have hh := he (r::r::w) (by
      intro p h
      simp only [List.mem_cons] at h ⊢
      exact h.elim Or.inl (fun h' => h'.elim Or.inl fun h'' => Or.inr (hw p h''))) (by
        rw [List.prod_cons,List.prod_cons,List.prod_cons,mul_pow,←mul_assoc,←sq]
        exact mul_dvd_mul_left _ hd)
    simpa only [List.prod_cons,walk,sq,mul_assoc] using hh

omit [Fintype (ClassGroup A)] in
theorem match_tree (f:room N→+*K₂) (x:Disk A e)
    (he:∀ w:Word,(∀ r∈w,r∈tame N)→w.prod∣(tame N).toList.prod^2→
      f (live N w.prod)=walk τ F x w) :
    f (depleted N) = onDisk τ F x (tree (tame N).toList) := by
  refine match_row τ F f _ _ ?_
  intro w hw hd
  rw [one_mul]
  exact he w (fun r h => Finset.mem_toList.mp (hw r h)) hd

theorem Scene.Sound.transmit {B:Type} {W:Scene N B} (s:W.Sound n)
    (hN:N=n*2^h) (hn:Odd n) (hc:(tame N).toList.prod^2 ∣ N)
    {x y:room N} (hy:y≠0) {U:PowerSeries ℤ_[2]}
    (he:dark N x=dark N y*U)
    (hg:PowerSeries.map PadicInt.toZMod U=deprived N)
    (g:B→K₂) (htrue:∀ᶠ t in W.l, W.atZ t x=W.atZ t y*g t) :
    ∀ᶠ t in W.l, ‖g t-W.atZ t (depleted N)‖ ≤ 2/3 := by
  obtain ⟨a,b,hb,ha,h⟩ := remove hN hn x y hy he
  have hn' : N≠0 := by rw [hN];exact mul_ne_zero (Spoke.odd_nz hn) (pow_ne_zero _ (by decide))
  exact s.pass hN hn hb (show light N a=light N (b*depleted N) by
    rw [ha,hg,map_mul,cusp_depleted hn' hc]) g (htrue.mono fun t ht => h _ _ ht)

#print axioms wide
#print axioms cusp_depleted
#print axioms match_tree
#print axioms Scene.Sound.transmit
end DotsCurve.Center.Receiver.CM.QSeries.Quay
