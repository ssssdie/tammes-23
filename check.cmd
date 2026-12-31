@echo off
setlocal
set "BASE=%~dp0"
set "PY=python"
if exist "%BASE%..\.venv\Scripts\python.exe" set "PY=%BASE%..\.venv\Scripts\python.exe"
if exist "%BASE%.venv\Scripts\python.exe" set "PY=%BASE%.venv\Scripts\python.exe"
set "PAUSE_ON_EXIT=1"
for %%a in (%*) do if /i "%%~a"=="--no-pause" set "PAUSE_ON_EXIT=0"
"%PY%" -B "%BASE%check.py" %*
set "RESULT=%ERRORLEVEL%"
if not "%RESULT%"=="0" echo Check failed. See the message above and REPRODUCE.md.
if "%PAUSE_ON_EXIT%"=="1" pause
exit /b %RESULT%
