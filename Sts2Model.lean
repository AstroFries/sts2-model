-- Root module for the Slay the Spire 2 formal logic model.
-- Reference: reference/sts2/

import Sts2Model.Core.Dec
import Sts2Model.Core.Ids
import Sts2Model.Core.Enums
import Sts2Model.Core.Rng
import Sts2Model.Core.SortedList

import Sts2Model.Model.Cost
import Sts2Model.Model.InternalData
import Sts2Model.Model.Card
import Sts2Model.Model.Power
import Sts2Model.Model.Creature
import Sts2Model.Model.Orb
import Sts2Model.Model.Player
import Sts2Model.Model.State
import Sts2Model.Model.History

import Sts2Model.Hook.Registry
import Sts2Model.Hook.ModHelper
import Sts2Model.Hook.RunBehavior
import Sts2Model.Hook.Behavior
import Sts2Model.Hook.Pipeline

import Sts2Model.Command.CreatureCmd
import Sts2Model.Command.CardCmd
import Sts2Model.Command.PowerCmd
import Sts2Model.Command.ArrowCmd
import Sts2Model.Command.OstyCmd
import Sts2Model.Command.PlayerCmd
import Sts2Model.Command.OrbCmd
import Sts2Model.Command.AttackCommand
import Sts2Model.Command.HookEffects

import Sts2Model.Combat.MonsterAI
import Sts2Model.Combat.GameAction
import Sts2Model.Combat.TurnLoop
import Sts2Model.Combat.EffectM
import Sts2Model.Combat.CardExec

import Sts2Model.Multiplayer.ActionQueueSet
import Sts2Model.Replay.Timeline
import Sts2Model.Replay.TraceCodec.Wire
import Sts2Model.Replay.TraceCodec.Encode
import Sts2Model.Replay.TraceCodec.Decode
import Sts2Model.Replay.TraceCodec.Verify
import Sts2Model.Replay.TraceCodec

import Sts2Model.Content.Types
import Sts2Model.Content.Powers.Core
import Sts2Model.Content.Powers.Combat
import Sts2Model.Content.Powers.Character
import Sts2Model.Content.Powers.Temporary
import Sts2Model.Content.Powers.Hive
import Sts2Model.Content.Powers.Underdocks
import Sts2Model.Content.Powers.Glory
import Sts2Model.Content.Powers.GloryCards
import Sts2Model.Content.Monsters.Underdocks
import Sts2Model.Content.Relics.Opening
import Sts2Model.Content.Relics.Combat
import Sts2Model.Content.Relics.CardFlow
import Sts2Model.Content.Relics.Run
import Sts2Model.Content.Cards.Hooks
import Sts2Model.Content.Cards.Ironclad
import Sts2Model.Content.Cards.Silent
import Sts2Model.Content.Cards.Defect
import Sts2Model.Content.Cards.Necrobinder
import Sts2Model.Content.Cards.Regent
import Sts2Model.Content.Cards.Fool
import Sts2Model.Content.Cards.Colorless
import Sts2Model.Content.Cards.Tokens
import Sts2Model.Content.Cards.Special
import Sts2Model.Content.Cards.Verify
import Sts2Model.Content.Potions.Common
import Sts2Model.Content.Potions.Character
import Sts2Model.Content.Potions.Hooks
import Sts2Model.Content.Potions.Verify
import Sts2Model.Content.Monsters.Act1
import Sts2Model.Content.Monsters.Act2
import Sts2Model.Content.Monsters.Act3
import Sts2Model.Content.Monsters.Generic
import Sts2Model.Content.Monsters.Verify
import Sts2Model.Content.Enchantments
import Sts2Model.Content.Monsters.Hooks
import Sts2Model.Content.CombatPools
import Sts2Model.Content.Registry

import Sts2Model.Mechanics.Orbs
import Sts2Model.Mechanics.Necrobinder
import Sts2Model.Mechanics.Regent
import Sts2Model.Mechanics.Fool
import Sts2Model.Mechanics.Melody
import Sts2Model.Mechanics.Dread

import Sts2Model.Run.Map
import Sts2Model.Run.Odds
import Sts2Model.Run.Rewards
import Sts2Model.Run.Merchant
import Sts2Model.Run.Acquisition
import Sts2Model.Run.Rooms
import Sts2Model.Run.CrystalSphere
import Sts2Model.Run.Expedition

import Sts2Model.Content.Characters.SharedPools
import Sts2Model.Content.Characters.Ironclad
import Sts2Model.Content.Characters.Silent
import Sts2Model.Content.Characters.Defect
import Sts2Model.Content.Characters.Necrobinder
import Sts2Model.Content.Characters.Regent
import Sts2Model.Content.Characters.Fool
import Sts2Model.Content.Characters.Verify
import Sts2Model.Content.Encounters.Ancients
import Sts2Model.Content.Encounters.Acts
import Sts2Model.Content.Encounters.Overgrowth

import Sts2Model.Catalog.Verify
import Sts2Model.Content.Encounters.Underdocks
import Sts2Model.Content.Encounters.Hive
import Sts2Model.Content.Encounters.Glory
import Sts2Model.Content.Relics.EventAncient
import Sts2Model.Content.Events.Quests
import Sts2Model.Content.Events.Overgrowth
import Sts2Model.Content.Events.Underdocks
import Sts2Model.Content.Events.Hive
import Sts2Model.Content.Events.Glory
import Sts2Model.Content.Events.SharedA
import Sts2Model.Content.Events.SharedB
import Sts2Model.Content.Powers.Wave6Core
import Sts2Model.Content.Powers.Wave6Combat
import Sts2Model.Content.Powers.Wave6CardFlow
import Sts2Model.Content.Powers.Wave6Pools
import Sts2Model.Content.Encounters.SeededRun
import Sts2Model.Run.MapGeneration
import Sts2Model.Run.MapFinalization
import Sts2Model.Content.Encounters.StandardMaps
import Sts2Model.Run.Party
import Sts2Model.Run.PartyCombat
import Sts2Model.Content.Encounters.PartyCombat

namespace Sts2Model

def projectVersion : String := "0.1.0"

end Sts2Model
