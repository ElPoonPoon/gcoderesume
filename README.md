# G-code Resume

Rescue a 3D print that failed part-way through, instead of starting again.

Load the original G-code, enter the height of the last printed layer, and G-code Resume writes a new file that carries on from the next layer. It leaves out the original homing, levelling, purge and start macro, and puts back the temperatures, fan speeds, acceleration, pressure advance and other settings that were in force at that point.

It can also thin out excessive retractions, a common cause of ground-down filament and failed prints.

> **Use at your own risk.** The new file moves the nozzle close to an existing print without homing first. A wrong height can crash the nozzle into the part. Read the new start block before printing, and stay with the printer until the first resumed layer is down.

## Features

**Resume a failed print**
- Finds the layer you measured in the file and starts on the next one, allowing for slicer Z offsets and variable layer heights.
- Reads settings from the original file, including temperatures passed to a start macro such as `START_PRINT EXTRUDER_TEMP=245 BED_TEMP=40`.
- Handles relative and absolute extrusion.
- **ACCURATE START** shows the layer line by line, so you can restart from the exact extrusion where the print stopped.
- The new start block can be edited before saving. Your edits are carried over when you change a setting.

**Fix excessive retractions**
- Remove retractions by travel distance, in 10 mm groups.
- Raise the average amount of filament extruded between retractions.
- **AUTO-FIX** limits how many times any one section of filament is retracted.
- **Retraction Analysis** lists the worst layers and plays back the nozzle's path, marking each retraction.
- Save your adjustments and apply them to other files by dropping them onto the program.


## Screenshots
### Main Window <img width="1184" height="835" alt="image" src="https://github.com/user-attachments/assets/3f4e0a8e-793a-45b6-ba83-51f6e5bdfd75" />
<br>


### Accurate Start <img width="1180" height="831" alt="image" src="https://github.com/user-attachments/assets/82199027-04e2-4cad-aa79-e17dc5c07438" />
<br>


### Retraction Analysis <img width="1184" height="834" alt="image" src="https://github.com/user-attachments/assets/a768bae6-1b45-44c2-b813-721dee3b3f33" />
<br>
<br>
Your original file is never changed.

## Install

### Windows
Download the exe from the releases section. Keep it in a folder you can write to, such as Documents, because saved settings and adjusted files are stored next to it.

### From source
You need Python 3.8 or newer with tkinter. There is nothing else to install.

```
python gcode_resume.py
```

tkinter comes with the standard Python installers for Windows and macOS. On Debian or Ubuntu:

```
sudo apt install python3-tk
```

You can drop a G-code file onto the window to load it. On macOS and Linux this also needs `pip install tkinterdnd2`.

## Resuming a print

The **Instructions** button in the program covers every step in detail. In short:

1. **Leave the part on the bed** and keep the motors on. Cancel without clearing the bed mesh if you can.
2. **Restore the position if the printer has forgotten it.** On Klipper, note the last Z shown in Fluidd or Mainsail, then send it from the console:
   ```
   SET_KINEMATIC_POSITION Z=56.890
   ```
   The number must be where the nozzle really is. This needs `enable_force_move: True` under `[force_move]` in `printer.cfg`.
3. **Load the bed mesh again** if it was cleared, for example with `BED_MESH_PROFILE LOAD=default`. Do this before measuring.
4. **Measure the print.** Lower the nozzle until it just touches a finished part of the top layer, and note the Z height.
5. **Load the original file and type that height.** Don't add a layer yourself. With 0.2 mm layers, entering 69.9 resumes at 70.1.
6. **If you think you can pinpoint precisely where in the current layer the print failed,** press ▼ once and use ACCURATE START to pick where it stopped.
7. **Check the start block** and save the new file.
8. **Get the printer ready.** Heat the nozzle and bed to the temperatures shown, prime the filament, and park the nozzle 5-10 mm above the top of the print, near the start point but not over the part.
9. **Start the new file** and watch the first layer.

## Reducing retractions

Every retraction drags the same short piece of filament back past the extruder gear. Some slicers will produce a high number of retractions over a section of filament on certain prints which can grind the filament down so much that the extruder gear ends up eating into the filament and slipping causing the filament to stop extruding. This effect is compounded if you have a setup with higher than desirable drag on the filament due to the bowden or spool setup, such as my own K1 Max. Reducing the amount of times any section of filament is sent back and forth through the extruder gear can significantly reduce failure rates due to this problem at the cost of some extra stringing.

Open **RETRACTION ADJUST** and pick a method:

| Method | What it does |
|---|---|
| Trim Retractions | Removes the travel-distance groups you tick |
| Advanced Retraction Reduction | Raises the average extrusion between retractions, thinning out the busiest places first |
| AUTO-FIX | Allows at most a set number of retractions over any one section of filament |

The travel moves stay in the file; only the retraction and its matching re-prime are removed. Fewer retractions can mean more stringing.

**For several files:** press **Save adjustments**, then drop G-code files onto the program's icon. Each adjusted copy is saved next to the program with `_adj` added to its name. Saving again replaces the old settings. To go back to opening files normally, delete `retraction_settings.json`.

## Compatibility

- **Firmware:** made mainly for Klipper. Common Marlin commands are recognised too, but Marlin has no equivalent of `SET_KINEMATIC_POSITION`.
- **Slicers:** recognises the layer markers written by OrcaSlicer, PrusaSlicer, SuperSlicer, Bambu Studio, Cura and Simplify3D. Files without markers are split by height.
- **Not supported:** binary G-code (`.bgcode`), zipped projects (`.3mf`) and files in inches. Export plain `.gcode` instead.

## Known limits

- The program can't see inside your printer's macros. If your start macro loads a bed mesh or heats a chamber, add those commands to the start block.
- Retractions around filament changes, and any without a matching re-prime, are left alone.
- Pausing before cancelling can leave the extruder motor on a reduced current. The start block has a commented-out `SET_TMC_CURRENT` line for this. Use your own printer's value.

## Building the .exe

On Windows:

```
py -m pip install pyinstaller
py -m PyInstaller --onefile --windowed --clean --name "GcodeResume" gcode_resume.py
```

## Reporting a problem

Please open an issue with your slicer, your printer firmware, what you entered and what happened. If you can, attach the G-code file, zipped.

## Support

Made by Thomas Cahill. If this saved one of your prints, you can [buy me a coffee on Ko-fi](https://ko-fi.com/tomcahill91).

## License

Released under the [GNU General Public License v3.0](LICENSE). The program comes with no warranty.
