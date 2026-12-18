import DotsCMPulseDescend

/-! CP1115–1126. The reductions used for projection are the actual
push-forwards of a single integral array. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire IsUltrametricDist
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical
local notation "K₂" => ℂ_[2]
variable {n h k:ℕ}
variable {a N:ℕ}
abbrev Joint (N h:ℕ):=M N × M h
abbrev Test (n:ℕ):=AddChar (M n) K₂

variable {D B V W:Type} [Fintype D] [AddCommMonoid V] [AddCommMonoid W]

def groupAt (s:D→B) (x:D→V) (b:B) : V:=∑d,if s d=b then x d else 0

theorem groupAt_map (s:D→B) (x:D→V) (f:V→+W) (b:B) :
    f (groupAt s x b)=groupAt s (f ∘ x) b:=by
  simp only [groupAt,map_sum,apply_ite,Function.comp_apply,map_zero]

theorem groupAt_test [Fintype B] (s:D→B) (x:D→K₂) (θ:B→K₂) :
    ∑b,θ b*groupAt s x b = ∑d,θ (s d)*x d:=by
  simp only [groupAt,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  simp

def truncate (hn:n≤N) (t:Joint N h) : Joint n h :=
  (ZMod.castHom (pow_dvd_pow 2 hn) (M n) t.1,t.2)

def centre (η:Test h) (x:Joint N h→K₂) : K₂:=
  ∑t,η t.2*x t

def shell (hn:n≤N) (θ:Test n) (η:Test h) (x:Joint N h→K₂) : K₂:=
  ∑t,(θ (truncate hn t).1*η t.2)*x t

theorem centre_group (f:V→+K₂) (x:Joint N h→V) (η:Test h) :
    test₁ η (f ∘ groupAt Prod.snd x)=centre η (f ∘ x):=by
  simp only [test₁,Function.comp_apply,groupAt_map]
  exact groupAt_test Prod.snd (f ∘ x) η

def cleared (hn:n≤N) (x:Joint N h→V) (t:Joint n h) :=
  (2^(n+2):ℕ) • groupAt (truncate hn) x t

theorem shell_clear (hn:n≤N) (f:V→+K₂) (x:Joint N h→V)
    (θ:Test n) (η:Test h) :
    test₂ θ η (f ∘ cleared hn x)=(2:K₂)^(n+2)*shell hn θ η (f ∘ x):=by
  have e:=groupAt_test (truncate (h:=h) hn) (f ∘ x) (fun t=>θ t.1*η t.2)
  rw [show shell hn θ η (f ∘ x) = _ from e.symm]
  simp only [test₂,Function.comp_apply,cleared,map_nsmul,groupAt_map,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _=>by ring

theorem project_centre (f:coeffs→+ℤ_[2]) (hf:f 1=1) (x:Joint N h→coeffs)
    {z:Test h→K₂} (hz:∃y:M h→ℤ_[2],∀η,z η=test₁ η (incl ∘ y))
    (hv:∀η,‖centre η (view 0 ∘ x)-z η‖≤(1/2:ℝ)^(k+h)) (η:Test h) :
    ‖centre η (put f ∘ x)-z η‖≤(1/2:ℝ)^k:=by
  obtain ⟨y,hy⟩:=hz
  rw [hy,←centre_group,←test₁_sub]
  refine project₁ f hf 0 (groupAt Prod.snd x) y ?_ η
  intro β
  have he:=hv β
  change ‖centre β ((view 0).toAddMonoidHom ∘ x)-z β‖≤_ at he
  rw [hy,←centre_group (view 0).toAddMonoidHom,←test₁_sub] at he
  exact he

theorem project_shell (f:coeffs→+ℤ_[2]) (hf:f 1=1) (i:ℤ)
    (x:Joint N h→coeffs) (hn:0<n) (hu:n≤N)
    {z:Test n→Test h→K₂}
    (hz:∃y:Joint n h→ℤ_[2],∀θ η,z θ η=test₂ θ η (incl ∘ y))
    (hv:∀θ η,θ.IsPrimitive→
      ‖(2:K₂)^(n+2)*shell hu θ η (view i ∘ x)-z θ η‖≤(1/2:ℝ)^(k+1+n+h))
    (θ:Test n) (η:Test h) (ht:θ.IsPrimitive) :
    ‖(2:K₂)^(n+2)*shell hu θ η (put f ∘ x)-z θ η‖≤(1/2:ℝ)^k:=by
  obtain ⟨y,hy⟩:=hz
  rw [hy,←shell_clear]
  refine projected f hf i (cleared hu x) y hn ?_ θ η ht
  intro α β hα
  have he:=hv α β hα
  change ‖(2:K₂)^(n+2)*shell hu α β ((view i).toAddMonoidHom ∘ x)-z α β‖≤_ at he
  rw [hy,←shell_clear hu (view i).toAddMonoidHom] at he
  exact he

#print axioms groupAt_map
#print axioms groupAt_test
#print axioms shell_clear
#print axioms project_centre
#print axioms project_shell
end DotsCurve.Center.Receiver.CM.AxisPair.Pulse
end

/-! CP1127–1141. Closure in the finite integral group ring. The requested
finite test range and all tame characters share one array. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire IsUltrametricDist
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical
local notation "K₂" => ℂ_[2]
variable {n h k:ℕ}

open Filter
variable {a N:ℕ}

theorem all_precisions {x y:K₂} (h:∀k:ℕ,‖x-y‖≤(1/2:ℝ)^k) : x=y:=by
  have ha:‖x-y‖≤0:=ge_of_tendsto
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:(0:ℝ)≤1/2) (by norm_num))
    (Eventually.of_forall h)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ha)

theorem incl_continuous : Continuous incl:=by
  have hi:Isometry incl:=by
    apply isometry_iff_dist_eq.mpr
    intro x y
    rw [dist_eq_norm,dist_eq_norm,←map_sub,incl_norm]
  exact hi.continuous

theorem exact_array {D J:Type} [Fintype D]
    (P:J→(D→ℤ_[2])→K₂) (hP:∀j,Continuous (P j)) (Z:J→K₂)
    (ht:∀k:ℕ,∃ C:D→ℤ_[2],∀j,‖P j C - Z j‖≤(1/2:ℝ)^k) :
    ∃ C:D→ℤ_[2],∀j,P j C=Z j:=by
  let S (k:ℕ):Set (D→ℤ_[2]):=⋂j,{C|‖P j C-Z j‖≤(1/2:ℝ)^k}
  have hc (k:ℕ):IsClosed (S k):=isClosed_iInter fun j=>
    isClosed_le ((hP j).sub continuous_const).norm continuous_const
  have hm (k:ℕ):S (k+1)⊆S k:=by
    intro C he
    refine Set.mem_iInter.mpr fun j=>?_ 
    have hv : ‖P j C-Z j‖≤(1/2:ℝ)^(k+1) := Set.mem_iInter.mp he j
    exact hv.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k))
  have hn (k:ℕ):(S k).Nonempty:=by
    obtain ⟨C,hw⟩:=ht k
    exact ⟨C,Set.mem_iInter.mpr hw⟩
  obtain ⟨C,hC⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hm hn (hc 0).isCompact hc
  exact ⟨C,fun j=>all_precisions fun k=>Set.mem_iInter.mp (Set.mem_iInter.mp hC k) j⟩

abbrev Goals (a N h:ℕ) :=
  (Test h) ⊕ (Σ n:ℕ,{z:Test n × Test h // a≤n ∧ n≤N ∧ z.1.IsPrimitive})

def action (a N h:ℕ) (j:Goals a N h) (C:Joint N h→ℤ_[2]) : K₂:=
  match j with
  | .inl η=>centre η (incl ∘ C)
  | .inr ⟨n,z⟩=>(2:K₂)^(n+2)*shell z.property.2.1 z.val.1 z.val.2 (incl ∘ C)

theorem action_continuous (j:Goals a N h) : Continuous (action a N h j):=by
  rcases j with η|⟨n,z⟩
  · exact continuous_finsetSum _ (fun t _=>continuous_const.mul
      (incl_continuous.comp (continuous_apply t)))
  exact continuous_const.mul (continuous_finsetSum _ (fun t _=>continuous_const.mul
    (incl_continuous.comp (continuous_apply t))))

def destination (Z:Test h→K₂) (Y:∀n:ℕ,Test n→Test h→K₂) (j:Goals a N h) : K₂:=
  match j with
  | .inl η=>Z η
  | .inr ⟨n,z⟩=>Y n z.val.1 z.val.2

def FiniteSheet (a N h:ℕ) (Z:Test h→K₂) (Y:∀n:ℕ,Test n→Test h→K₂) : Prop:=
  ∃ C:Joint N h→ℤ_[2],(∀η,centre η (incl ∘ C)=Z η) ∧
    ∀n:ℕ,a≤n→∀hu:n≤N,∀(θ:Test n)(η:Test h),θ.IsPrimitive→
      (2:K₂)^(n+2)*shell hu θ η (incl ∘ C)=Y n θ η

theorem finite_of_wire {Z:Test h→K₂} {Y:∀n:ℕ,Test n→Test h→K₂}
    (ha:0<a) (hz:∃v:M h→ℤ_[2],∀η,Z η=test₁ η (incl ∘ v))
    (hy:∀n,a≤n→n≤N→∃v:Joint n h→ℤ_[2],∀θ η,Y n θ η=test₂ θ η (incl ∘ v))
    (hw:∀k:ℕ,∃x:Joint N h→coeffs,
      (∀η,‖centre η (view 0 ∘ x)-Z η‖≤(1/2:ℝ)^k) ∧
      ∀n,a≤n→∀hu:n≤N,∀(θ:Test n)(η:Test h),θ.IsPrimitive→
        ‖(2:K₂)^(n+2)*shell hu θ η (view (-(↑(n+2):ℤ)) ∘ x)-Y n θ η‖≤(1/2:ℝ)^k) :
    FiniteSheet a N h Z Y:=by
  obtain ⟨f,hf⟩:=projection
  have hr:∀k:ℕ,∃C:Joint N h→ℤ_[2],∀j:Goals a N h,
      ‖action a N h j C-destination Z Y j‖≤(1/2:ℝ)^k:=by
    intro k
    obtain ⟨x,hc,hs⟩:=hw (k+1+N+h)
    refine ⟨f ∘ x,?_⟩
    rintro (η|⟨n,⟨⟨θ,η⟩,hn,hu,ht⟩⟩)
    · refine project_centre f hf x hz (fun β=>?_) η
      exact (hc β).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    refine project_shell f hf (-(↑(n+2):ℤ)) x (lt_of_lt_of_le ha hn) hu
      (hy n hn hu) (fun α β hα=>?_) θ η ht
    exact (hs n hn hu α β hα).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  obtain ⟨C,hC⟩:=exact_array (action a N h) action_continuous (destination Z Y) hr
  exact ⟨C,fun η=>hC (.inl η),fun n hn hu θ η ht=>hC (.inr ⟨n,⟨(θ,η),hn,hu,ht⟩⟩)⟩

#print axioms all_precisions
#print axioms exact_array
#print axioms action_continuous
#print axioms finite_of_wire
end DotsCurve.Center.Receiver.CM.AxisPair.Pulse
end